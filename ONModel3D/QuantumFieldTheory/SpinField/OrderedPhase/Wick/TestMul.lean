module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment

/-! Pointwise products of real Schwartz tests for localizing a slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)

def testMul (f g : RealTest) : RealTest := SchwartzMap.smulLeftCLM ℝ (⇑f) g

@[simp] theorem testMul_apply (f g : RealTest) (x : Point 2) :
    testMul f g x = f x * g x :=
  SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth g x

theorem tsupport_testMul_left (f g : RealTest) :
    tsupport (⇑(testMul f g)) ⊆ tsupport (⇑f) :=
  (SchwartzMap.tsupport_smulLeftCLM_subset (⇑f) g).trans Set.inter_subset_right

theorem tsupport_testMul_right (f g : RealTest) :
    tsupport (⇑(testMul f g)) ⊆ tsupport (⇑g) :=
  (SchwartzMap.tsupport_smulLeftCLM_subset (⇑f) g).trans Set.inter_subset_left

theorem hasCompactSupport_testMul_left {f : RealTest} (hf : HasCompactSupport (⇑f))
    (g : RealTest) : HasCompactSupport (⇑(testMul f g)) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_testMul_left f g)

theorem hasCompactSupport_testMul_right (f : RealTest) {g : RealTest}
    (hg : HasCompactSupport (⇑g)) : HasCompactSupport (⇑(testMul f g)) :=
  hg.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_testMul_right f g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
