"""CPU checks for notebook assembly. Use archived metrics in place of CUDA training."""
from pathlib import Path
import inspect
import json
root = Path(__file__).parent
cells = [''.join(cell['source']) for cell in json.loads(
    (root/'study-full.ipynb').read_text())['cells'][1:]]
for i,src in enumerate(cells):
    compile(src,f'cell{i}','exec')
def saved(name):
    return json.loads((root/(name+'.json')).read_text())
ns = {}
exec(cells[1],ns)
exec(cells[2].rsplit("development=jobs",1)[0],ns)
loader = ns['read']
assert str(inspect.signature(loader))=='(part, windows=0)'
ns['development'] = saved('all_development')[:36]
ns['jobs'] = lambda stage: saved('all_development')[36:]
exec(cells[3],ns)
assert ns['rates']==saved('ext_rates') and ns['read'] is loader
exec(cells[4].rsplit('heldout=final_runs',1)[0],ns)
assert ns['read'] is loader
exec(cells[5].rsplit('replication=replicate',1)[0],ns)
assert str(inspect.signature(ns['read']))=='(part, windows=0)'
print('CPU notebook checks passed. GPU training, download and export skipped.')
