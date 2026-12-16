module

public import ErdosNesetrilDelta4.FastCert2ClearA1
public import ErdosNesetrilDelta4.FastCert2ClearA2

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Fast

theorem two_clear_lo (n : Fin 32) : fTest 2 false ⟨n.val, by omega⟩ = true := by
  fin_cases n
  · exact fc2cl_0
  · exact fc2cl_1
  · exact fc2cl_2
  · exact fc2cl_3
  · exact fc2cl_4
  · exact fc2cl_5
  · exact fc2cl_6
  · exact fc2cl_7
  · exact fc2cl_8
  · exact fc2cl_9
  · exact fc2cl_10
  · exact fc2cl_11
  · exact fc2cl_12
  · exact fc2cl_13
  · exact fc2cl_14
  · exact fc2cl_15
  · exact fc2cl_16
  · exact fc2cl_17
  · exact fc2cl_18
  · exact fc2cl_19
  · exact fc2cl_20
  · exact fc2cl_21
  · exact fc2cl_22
  · exact fc2cl_23
  · exact fc2cl_24
  · exact fc2cl_25
  · exact fc2cl_26
  · exact fc2cl_27
  · exact fc2cl_28
  · exact fc2cl_29
  · exact fc2cl_30
  · exact fc2cl_31

end ErdosNesetrilDelta4.Appendix.Fast
