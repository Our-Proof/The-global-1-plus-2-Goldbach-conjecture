#!/bin/bash
cd /e/code/chen/chen-claude-team/agents/V5_indep_1plus2
printf "%s\n" 090 091 092 093 094 095 096 097 098 099 100 101 102 103 104 | xargs -P 7 -I{} sh -c '/e/Anaconda/python -I runall.py {} full > res/{}.err 2>&1'
echo ALLDONE > res/ALLDONE
