import statistics as st, collections
rows=collections.defaultdict(list)
for l in open('/workspace/phase2/ct.txt'):
    p=l.split()
    if len(p)<13: continue
    rows[p[0]].append((int(p[3]),int(p[7]),int(p[11]),int(p[4])+int(p[8])+int(p[12])))
print("| module | N | A/A median old#1 / old#2 (ms) | A/A spread ‰ | old median (ms) | new median (ms) | gain ‰ | gate (gain ≥ 2×spread) | errors |")
print("|---|---|---|---|---|---|---|---|---|")
for m,r in rows.items():
    a1=st.median(x[0] for x in r); a2=st.median(x[2] for x in r); b=st.median(x[1] for x in r)
    sp=abs(a1-a2)*1000/min(a1,a2); old=st.median([x[0] for x in r]+[x[2] for x in r])
    g=(old-b)*1000/old; err=sum(1 for x in r if x[3])
    print(f"| {m} | {len(r)} | {a1:.0f} / {a2:.0f} | {sp:.0f} | {old:.0f} | {b:.0f} | {g:.0f} | {'PASS' if g>=2*sp and g>0 and err==0 else 'fail'} | {err} |")
