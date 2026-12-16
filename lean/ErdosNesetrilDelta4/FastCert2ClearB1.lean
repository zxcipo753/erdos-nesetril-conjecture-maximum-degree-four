module

public import ErdosNesetrilDelta4.FastBoard

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Fast

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_32 : fTest 2 false ⟨32, by decide⟩ = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_36 : fTest 2 false ⟨36, by decide⟩ = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_40 : fTest 2 false ⟨40, by decide⟩ = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_44 : fTest 2 false ⟨44, by decide⟩ = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_48 : fTest 2 false ⟨48, by decide⟩ = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_52 : fTest 2 false ⟨52, by decide⟩ = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_56 : fTest 2 false ⟨56, by decide⟩ = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
theorem fc2cl_60 : fTest 2 false ⟨60, by decide⟩ = true := by
  decide +kernel

end ErdosNesetrilDelta4.Appendix.Fast
