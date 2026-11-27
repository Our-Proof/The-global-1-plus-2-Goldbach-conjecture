import json,glob
rows=[json.loads(l) for f in sorted(glob.glob('res/*.jsonl')) for l in open(f)]
lo=[(t['rem']/t['logrem'],r['cmd'],r['a'],t['theta'],t['rem'],t['logrem'],t['net'],t['lognet']) for r in rows for t in r['th'] if t['logrem']>1e-6 and t['rem']<t['logrem']]
print(len(lo)); 
for x in sorted(lo)[:12]: print(x)
# rem ratio by command
import statistics
for c in sorted(set(r['cmd'] for r in rows)):
    rr=[t['rem']/t['logrem'] for r in rows if r['cmd']==c for t in r['th'] if t['logrem']>1e-6]
    if rr: print(c,len(rr),'ratio min %.3f med %.3f max %.3f'%(min(rr),statistics.median(rr),max(rr)))
# at thetas with the largest log net per cell: use best-theta rows
tot=0;bad=0
for r in rows:
    t=max(r['th'],key=lambda t:t['lognet'])
    if t['rem']>t['logrem']*1.0: tot+=1
print('best-theta rows with my rem>log rem',tot,len(rows))
