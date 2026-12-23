import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_2 : checkPairs regBlk0 regBlk2 = true := by decide
theorem rest_ok_1_3 : checkPairs regBlk1 regBlk3 = true := by decide
theorem rest_ok_1_5 : checkPairs regBlk1 aug2Blk0 = true := by decide
theorem rest_ok_1_6 : checkPairs regBlk1 aug2Blk1 = true := by decide
theorem rest_ok_1_10 : checkPairs regBlk1 aug6Blk0 = true := by decide
theorem rest_ok_2_7 : checkPairs regBlk2 aug3Blk0 = true := by decide
theorem rest_ok_2_9 : checkPairs regBlk2 aug5Blk0 = true := by decide
theorem rest_ok_3_5 : checkPairs regBlk3 aug2Blk0 = true := by decide
theorem rest_ok_3_8 : checkPairs regBlk3 aug4Blk0 = true := by decide
theorem rest_ok_4_4 : checkPairs aug1Blk0 aug1Blk0 = true := by decide
theorem rest_ok_4_7 : checkPairs aug1Blk0 aug3Blk0 = true := by decide
theorem rest_ok_4_8 : checkPairs aug1Blk0 aug4Blk0 = true := by decide
theorem rest_ok_4_9 : checkPairs aug1Blk0 aug5Blk0 = true := by decide
theorem rest_ok_5_9 : checkPairs aug2Blk0 aug5Blk0 = true := by decide
theorem rest_ok_6_7 : checkPairs aug2Blk1 aug3Blk0 = true := by decide
theorem rest_ok_6_8 : checkPairs aug2Blk1 aug4Blk0 = true := by decide
theorem rest_ok_6_10 : checkPairs aug2Blk1 aug6Blk0 = true := by decide
theorem o0_noM_ok_0_0 : checkPairs o0Blk0 (regBlk0.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_1 : checkPairs o0Blk0 (regBlk1.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_2 : checkPairs o0Blk0 (regBlk2.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_3 : checkPairs o0Blk0 (regBlk3.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_4 : checkPairs o0Blk0 (aug1Blk0.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_5 : checkPairs o0Blk0 (aug2Blk0.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_6 : checkPairs o0Blk0 (aug2Blk1.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_7 : checkPairs o0Blk0 (aug3Blk0.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_8 : checkPairs o0Blk0 (aug4Blk0.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_9 : checkPairs o0Blk0 (aug5Blk0.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_10 : checkPairs o0Blk0 (aug6Blk0.filter fun e => !e.hasM) = true := by decide

end Das.Strict
