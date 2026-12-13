settings()
tr=read('train')
dv=read('validation',256)
old=STEPS
STEPS=40
for k in ('phase','attention','selective'):
    a=fit(k,609,.003,tr,dv,None,graph=False)
    b=fit(k,609,.003,tr,dv,None,graph=True)
    print(k,a['first'],a['last'],b['last'],a['val'],b['val'],a['sec'],b['sec'],flush=True)
    assert abs(a['val']-b['val'])<.01 and not b['failed']
STEPS=old
