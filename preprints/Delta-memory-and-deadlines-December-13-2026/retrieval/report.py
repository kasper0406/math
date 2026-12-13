"""Recompute descriptive tables and paired conditional tests from saved runs."""
from pathlib import Path
import math,itertools,statistics,csv,json
from statistics import mean,median
ROOT=Path(__file__).resolve().parent
def read(name):return [json.loads(s) for s in (ROOT/f'{name}.jsonl').read_text().splitlines()]
def write(name,rows):
    with (ROOT/name).open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)

def ranks(x):
    sx=sorted(x)
    return [sx.index(t)+.5*(sx.count(t)-1) for t in x]
def rho(x,y):
    if len(set(x))==1 or len(set(y))==1:return float('nan')
    return statistics.correlation(ranks(x),ranks(y))
def correlations(groups,key):
    return [rho([r[key] for r in g],[r['test_acc'] for r in g]) for g in groups]
def finite(vals):
    return [x for x in vals if math.isfinite(x)]
def fmt(values):
    return ' '.join('-' if not math.isfinite(x) else f'{x:.5f}' for x in values)
def agg(rows):
    return {k:mean(r[k] for r in rows) for k,v in rows[0].items() if isinstance(v,(int,float))}
def contrast(x):
    av=mean(x)
    radius=2.26215716*statistics.stdev(x)/math.sqrt(len(x))
    p=sum(abs(sum(t*s for t,s in zip(x,h)))>=abs(sum(x))-1e-14 for h in itertools.product([-1,1],repeat=len(x)))/2**len(x)
    return [av,av-radius,av+radius,sum(t>0 for t in x),p]
def run():
    dev=read('dev')
    test=read('test')
    assert len(dev)==42 and len(test)==70
    assert not any(r['failed'] for r in dev+test)
    modes=['dense','rope','phase','fixed','selective','hybrid','attention']
    def group(m):return sorted([r for r in test if r['mode']==m],key=lambda r:r['seed'])
    stats=['target','rho','gaussian','mc','early','mass','retention']
    out=[]
    lag=[]
    print('Training seconds from update loops dev/test',sum(x['train_seconds'] for x in dev),sum(x['train_seconds'] for x in test))
    print('Dev CE by peak .003 .01 .03')
    for m in modes:
        vals=[mean(mean(r['dev']['ce']) for r in dev if r['mode']==m and r['peak']==lr) for lr in [.003,.01,.03]]
        assert all(r['peak']==[.003,.01,.03][vals.index(min(vals))] for r in group(m))
        print(m,fmt(vals))
    for m in modes:
        runs=group(m)
        assert [x['seed'] for x in runs]==list(range(511,521))
        for r in runs:
            row={k:r[k] for k in ['mode','seed','params','peak','train_seconds']}
            for length in ('test','long'):
                for stat in ['acc','ce']:
                    row[length+'_'+stat]=mean(r[length][stat])
            row.update({s:mean(r['diag'][s]) if s in r['diag'] else None for s in stats})
            out.append(row)
        for t in range(64):
            row=dict(mode=m,lag=t+1,proximity=-(t+1),
                test_acc=mean(r['test']['acc'][t] for r in runs),test_ce=mean(r['test']['ce'][t] for r in runs))
            for s in stats:row[s]=mean(r['diag'][s][t] for r in runs) if s in runs[0]['diag'] else None
            lag.append(row)
    write('runs.csv',out)
    write('lags.csv',lag)
    print('Test mode params peak seconds acc64 ce64 acc128 ce128 '+' '.join(stats))
    for m in modes:
        info=agg([r for r in out if r['mode']==m])
        print(m,fmt([info[k] for k in ['params','peak','train_seconds','test_acc','test_ce','long_acc','long_ce']+stats if k in info]))
    print('Primary paired accuracy contrast, CI, wins, p')
    for a,b in [('phase','dense'),('hybrid','phase')]:
        print(a,b,fmt(contrast([mean(x['test']['acc'])-mean(y['test']['acc']) for x,y in zip(group(a),group(b))])))
    print('Other descriptive paired accuracy contrasts')
    for a,b in [('phase','fixed'),('phase','rope'),('hybrid','dense'),('selective','dense')]:
        print(a,b,fmt(contrast([mean(x['test']['acc'])-mean(y['test']['acc']) for x,y in zip(group(a),group(b))])))
    gdn=[r for r in lag if r['mode']!='attention']
    gs=[[r for r in gdn if r['mode']==m] for m in modes[:-1]]
    gt=[[r for r in gdn if r['lag']==t+1] for t in range(64)]
    print('Early score Spearman across 384 means, architecture, median within-lag, then within dense rope phase fixed selective hybrid')
    for key in ['proximity']+stats:
        v=correlations([gdn,[agg(g) for g in gs]],key)
        across=finite(correlations(gt,key))
        v.append(median(across) if across else math.nan)
        print(key,fmt(v+correlations(gs,key)))
    print('Lag results, accuracy')
    sample=[1,15,16,17,31,32,33,47,48,49,63,64]
    print('lags',*sample)
    for m in modes:print(m,fmt([r['test_acc'] for r in lag if r['mode']==m and r['lag'] in sample]))
    print('Test by quarter')
    for m in modes:
        print(m,fmt([mean(r['test_acc'] for r in lag if r['mode']==m and (r['lag']-1)//16==t) for t in range(4)]))
if __name__=='__main__':run()
