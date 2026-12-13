"""Recompute the 32-wide replication."""
from report import *
from math import sqrt
def report():
    runs=read('wide')
    assert len(runs)==48 and not any(r['failed'] for r in runs)
    print('Training seconds from update loops',sum(r['train_seconds'] for r in runs))
    rows=[]
    for r in runs:
        lags=[32,64] if r['task']=='gap32' else [16,80]
        row={k:r[k] for k in ['mode','task','seed','params','train_seconds']}
        for k in ('acc','ce'):
            row[k]=mean(r['test'][k][t-1] for t in lags)
        row.update(near=r['test']['acc'][lags[0]-1],far=r['test']['acc'][lags[-1]-1])
        rows.append(row)
    write('wide_runs.csv',rows)
    def get(task,m):
        x=sorted([r for r in rows if r['task']==task and r['mode']==m],key=lambda r:r['seed'])
        assert [r['seed'] for r in x]==list(range(711,719))
        return x
    def diff(task):
        return [r['acc']-s['acc'] for r,s in zip(get(task,'cyclic'),get(task,'phase'))]
    print('Task model parameters accuracy CE near-accuracy far-accuracy')
    for t in ['gap32','gap64']:
        for m in ['dense','phase','cyclic']:
            g=agg(get(t,m))
            print(t,m,fmt([g[k] for k in ['params','acc','ce','near','far']]))
    print('Primary paired differences, 95% paired t CI, wins, two-sided exact sign-flip p')
    gap=diff('gap32')
    for k,v in [('gap32',gap),('interaction',[a-b for a,b in zip(gap,diff('gap64'))])]:
        a=mean(v)
        h=2.36462425*statistics.stdev(v)/sqrt(8)
        p=sum(abs(sum(i*j for i,j in zip(v,s)))>=abs(sum(v))-1e-14 for s in itertools.product([-1,1],repeat=8))/256
        print(k,fmt([a,a-h,a+h,sum(x>0 for x in v),p]))
if __name__=='__main__':report()
