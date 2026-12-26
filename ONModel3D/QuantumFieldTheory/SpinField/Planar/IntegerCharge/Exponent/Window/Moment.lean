module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator

/-! The second window supplies the positive charges and the first
window supplies their conjugates. The two labels on a given side
can be different even when they shrink to the same center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Scaling Scaling.Collision

theorem IsProbabilityTest.window {f : RealTest} (hf : IsProbabilityTest f) : Window f :=
  ⟨hf.1, hf.2.1⟩

theorem pairing_eq (μ : FieldLaw 2) (f g : RealTest) :
    pairing μ f g = moment μ [g] [f] :=
  (moment_singleton μ g f).symm

theorem fourPoint_eq (μ : FieldLaw 2) (f g : Fin 2 → RealTest) :
    fourPoint μ f g = moment μ [g 0, g 1] [f 0, f 1] := by
  simp only [fourPoint, moment, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem fourPoint_real {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
    {f g : Fin 2 → RealTest} (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i)) :
    (fourPoint μ f g).im = 0 := by
  rw [fourPoint_eq]
  exact congrArg Complex.im (hm.stable.symmetric.real [⟨g 0,hg 0⟩,⟨g 1,hg 1⟩]
    [⟨f 0,hf 0⟩,⟨f 1,hf 1⟩])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
