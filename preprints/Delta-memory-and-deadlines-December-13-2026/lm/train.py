# concatenate after model.py
def read(part,windows=0):
    raw=bytearray(pathlib.Path(f'wiki_{part}.txt').read_bytes())
    y=torch.frombuffer(raw,dtype=torch.uint8).to('cuda')
    if not windows:return y
    start=torch.linspace(0,len(y)-T-1,windows,dtype=torch.double).round().long()
    assert (start.diff()>T).all()
    return y[start.cuda()[:,None]+torch.arange(T+1,device='cuda')].long()

@torch.no_grad()
def score(net,rows):
    return float(torch.stack([ce(net,r) for r in rows.split(32)]).mean())

def ce(net,r):
    return F.cross_entropy(net(r[:,:-1]).flatten(0,1),r[:,1:].flatten())

def fit(kind,seed,peak,tr,dev,test,diag=None,graph=True):
    torch.cuda.synchronize()
    start=time.perf_counter()
    torch.manual_seed(seed)
    net=LM(kind).cuda()
    raw=torch.randint(len(tr)-T,(STEPS,B),generator=torch.Generator().manual_seed(seed+60000))
    batches=tr[raw.cuda()[:,:,None]+torch.arange(T+1,device='cuda')].long()
    sched=[peak*(t/32 if t<=32 else .55+.45*math.cos(math.pi*(t-32)/(STEPS-32))) for t in range(1,STEPS+1)]
    lrs=torch.tensor(sched,device='cuda')
    lr=lrs[0].clone()
    opt=torch.optim.AdamW(net.parameters(),lr=lr,weight_decay=.01,capturable=True,fused=True)
    data=batches[0].clone()
    def step():
        opt.zero_grad(set_to_none=True)
        objective=ce(net,data)
        objective.backward()
        norm=nn.utils.clip_grad_norm_(net.parameters(),1.)
        opt.step()
        return torch.stack([objective.detach(),norm.detach()])
    log=torch.empty((STEPS,2),device='cuda')
    # Capture is a recording operation, replay performs step 5.
    ticks={}
    stream=torch.cuda.Stream()
    stream.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(stream):
        for j in range(STEPS):
            lr.copy_(lrs[j])
            data.copy_(batches[j])
            if not graph or j<4:
                sample=step()
            else:
                if j==4:
                    cg=torch.cuda.CUDAGraph()
                    with torch.cuda.graph(cg,stream=stream):sample=step()
                cg.replay()
            log[j].copy_(sample)
            if j+1 in (64,256):
                ticks['dev'+str(j+1)]=score(net,dev[:64])
    torch.cuda.current_stream().wait_stream(stream)
    torch.cuda.synchronize()
    seconds=time.perf_counter()-start
    assert int(next(iter(opt.state.values()))['step'])==STEPS
    finite=bool(log.isfinite().all())
    rec=dict(kind=kind,seed=seed,peak=peak,params=sum(p.numel() for p in net.parameters()),**ticks,
             sec=seconds,failed=not finite,first=float(log[0,0]),last=float(log[-1,0]),val=score(net,dev) if finite else 1e6)
    if test is not None and finite:
        rec['test']=score(net,test)
        if diag is not None:rec['diagnostics']=diag(net,dev[:64])
    return rec

def settings():
    torch.set_float32_matmul_precision('high')
    torch.backends.cudnn.allow_tf32=True
    print('GPU',torch.cuda.get_device_name(),torch.__version__,torch.version.cuda,flush=True)

def jobs(stage,chosen=None,diag=None):
    settings()
    tr=read('train')
    dev=read('validation',256)
    test=None if stage=='dev' else read('test',512)
    records=[]
    for seed in (range(610,612) if stage=='dev' else range(620,628)):
        trials=[(k,seed,r) for k in TYPES for r in (RATES if stage=='dev' else [chosen[k]])]
        random.Random(seed+877).shuffle(trials)
        for args in trials:
            result=fit(*args,tr,dev,test,diag)
            print('RECORD',json.dumps(result,allow_nan=False),flush=True)
            with open('phase_'+stage+'.jsonl','a') as f:f.write(json.dumps(result,allow_nan=False)+'\n')
            records.append(result)
    return records
