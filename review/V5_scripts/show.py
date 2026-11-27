import json,sys,glob
for f in sorted(glob.glob('res/*.jsonl')):
    for ln in open(f):
        r=json.loads(ln)
        print(r['cmd'],r['i'],'[%s,%s]'%(r['a'],r['b']),'sec %.0f'%r['sec'],'Vlo %.6g/%.6g lower %.7f/%.7f half %.6f/%.6f budget %.6f/%.6f'%(r['v'],r['logv'],r['lower'],r['loglower'],r['half'],r['loghalf'],r['budget'],r['logbudget']))
        for t in r['th']:
            print('    th',t['theta'],'main %.6f/%.6f rem %.3g/%.3g net %.6f/%.6f'%(t['main'],t['logmain'],t['rem'],t['logrem'],t['net'],t['lognet']),'cut',t['cutoff'],t['logcutoff'])
