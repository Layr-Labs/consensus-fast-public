import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_1 : checkPairs regBlk0 regBlk1 = true := by decide
theorem rest_ok_0_4 : checkPairs regBlk0 aug1Blk0 = true := by decide
theorem rest_ok_0_6 : checkPairs regBlk0 aug2Blk1 = true := by decide
theorem rest_ok_1_2 : checkPairs regBlk1 regBlk2 = true := by decide
theorem rest_ok_1_7 : checkPairs regBlk1 aug3Blk0 = true := by decide
theorem rest_ok_1_9 : checkPairs regBlk1 aug5Blk0 = true := by decide
theorem rest_ok_1_10 : checkPairs regBlk1 aug5Blk1 = true := by decide
theorem rest_ok_2_8 : checkPairs regBlk2 aug4Blk0 = true := by decide
theorem rest_ok_3_4 : checkPairs regBlk3 aug1Blk0 = true := by decide
theorem rest_ok_3_6 : checkPairs regBlk3 aug2Blk1 = true := by decide
theorem rest_ok_3_7 : checkPairs regBlk3 aug3Blk0 = true := by decide
theorem rest_ok_4_7 : checkPairs aug1Blk0 aug3Blk0 = true := by decide
theorem rest_ok_4_10 : checkPairs aug1Blk0 aug5Blk1 = true := by decide
theorem rest_ok_5_6 : checkPairs aug2Blk0 aug2Blk1 = true := by decide
theorem rest_ok_5_7 : checkPairs aug2Blk0 aug3Blk0 = true := by decide
theorem rest_ok_5_10 : checkPairs aug2Blk0 aug5Blk1 = true := by decide
theorem rest_ok_6_11 : checkPairs aug2Blk1 aug6Blk0 = true := by decide
theorem rest_ok_7_9 : checkPairs aug3Blk0 aug5Blk0 = true := by decide
theorem rest_ok_8_8 : checkPairs aug4Blk0 aug4Blk0 = true := by decide
theorem rest_ok_8_10 : checkPairs aug4Blk0 aug5Blk1 = true := by decide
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
theorem o0_noM_ok_0_10 : checkPairs o0Blk0 (aug5Blk1.filter fun e => !e.hasM) = true := by decide
theorem o0_noM_ok_0_11 : checkPairs o0Blk0 (aug6Blk0.filter fun e => !e.hasM) = true := by decide

end Das.Strict
