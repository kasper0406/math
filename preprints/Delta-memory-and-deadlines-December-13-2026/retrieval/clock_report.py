"""Analyze the frozen clock experiment from saved JSONL."""
from report import *
arms=['dense','phase','phase14','fixed','cyclic','cycle0']
tasks={'fixed24':[24],'gap16':[16,32],'gap32':[8,40],'all':list(range(1,65))}
def results():
    dev=read('clock_dev')
    test=read('clock_test')
    assert len(dev)==144 and len(test)==240
    assert all(not r['failed'] for r in dev+test)
    print('Training seconds from update loops dev/test',sum(x['train_seconds'] for x in dev),sum(x['train_seconds'] for x in test))
    stats=['target','rho','gaussian','mc','early','mass','retention']
    rows=[]
    for r in test:
        lags=tasks[r['task']]
        row={k:r[k] for k in ['mode','task','seed','peak','train_seconds']}
        for k in stats:row[k]=mean(r['diag'][k][j-1] for j in lags)
        for k in ['acc','ce']:row['test_'+k]=mean(r['test'][k][j-1] for j in lags)
        row['proximity']=-mean(lags)
        rows.append(row)
    write('clock_runs.csv',rows)
    def group(task,mode):
        return sorted([r for r in rows if r['task']==task and r['mode']==mode],key=lambda r:r['seed'])
    merged=[]
    for task in tasks:
        print(task,'mode peak dev .003 .01 .03 final acc ce, first/last requested acc, early rho target retention')
        for mode in arms:
            seq=group(task,mode)
            assert [r['seed'] for r in seq]==list(range(611,621))
            g=agg(seq)
            losses={lr:mean(r['dev']['ce'] for r in dev if r['mode']==mode and r['task']==task and r['peak']==lr)
                                    for lr in [.003,.01,.03]}
            assert all(x['peak']==min(losses,key=losses.get) for x in seq)
            te=[r for r in test if r['mode']==mode and r['task']==task]
            ends=[mean(r['test']['acc'][j-1] for r in te) for j in [tasks[task][0],tasks[task][-1]]]
            print(mode,fmt([g['peak'],*losses.values(),g['test_acc'],g['test_ce'],*ends,g['rho'],g['target'],g['retention']]))
            merged.append(dict(mode=mode,task=task,**g))
    write('clock_means.csv',merged)
    def pair(task,a='cyclic',b='phase'):
        return [r['test_acc']-s['test_acc'] for r,s in zip(group(task,a),group(task,b))]
    print('Primary paired accuracy contrast, CI, wins, p')
    gap=pair('gap16')
    print('gap16 cyclic minus phase',fmt(contrast(gap)))
    print('gap16 minus gap32 interaction',fmt(contrast([x-y for x,y in zip(gap,pair('gap32'))])))
    print('Secondary paired accuracy contrasts')
    for a,b in [('cyclic','phase'),('cyclic','phase14'),('cycle0','fixed'),('cyclic','dense')]:
        for task in tasks:
            print(task,a,b,fmt(contrast(pair(task,a,b))))
    print('Update-48 predictor correlations over 24 means, then by task')
    for k in ['proximity']+stats:
        print(k,fmt(correlations([merged]+[[r for r in merged if r['task']==t] for t in tasks],k)))
if __name__=='__main__':results()
