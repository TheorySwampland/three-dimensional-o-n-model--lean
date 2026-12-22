module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wightman
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import OSReconstruction.Wightman.SchwartzTensorProduct

/-! A nonzero truncated four-point function detects a nonzero one-field
vector in the common vacuum representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D (wickSum)
open QFTModel.Ising3D.QuantumFieldTheory (HasNonzeroTruncatedFourPoint)

/-- The diagonal two-point function on the conjugate pair is the squared
norm of a single field applied to the vacuum. -/
private theorem act_vacuum_eq_zero {d : ℕ} {H Label : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {J : JointField d H Label} {W : JointDistribution d Label}
    (hr : J.IsRegular) (hw : J.Represents W) (i : Label) (hi : J.adjoint i = i)
    (hz : W 2 (fun _ => i) = 0) (f : SchwartzMap (Point d) ℂ) :
    J.act i f J.vacuum = 0 := by
  apply Subtype.ext
  change (J.act i f J.vacuum).val = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [hr.adjoint, hi]
  let g := ![JointField.conjugate f, f]
  have he := hw 2 (fun _ => i) g (SchwartzMap.productTensor g)
    (SchwartzMap.productTensor_apply g)
  rw [hz] at he
  exact he.symm

/-- A violation of Wick factorization forces a nonzero two-point function.
Otherwise the rightmost field would annihilate the vacuum on every product test. -/
theorem two_ne_zero_of_truncated {N : ℕ+} {W : JointDistribution 2 (Fin N)}
    (hW : IsWightmanMultiplet W) (i : Fin N)
    (h₄ : HasNonzeroTruncatedFourPoint (fun n => W n (fun _ => i))) :
    W 2 (fun _ => i) ≠ 0 := by
  intro hz
  obtain ⟨H, _, _, _, J, hr, hi, _, hw⟩ := hW.vacuum
  obtain ⟨f, F, P, hF, _, hne⟩ := h₄
  have hv := act_vacuum_eq_zero hr hw i (hi i) hz (f 3)
  have hzero : J.wordVector (fun _ => i) f = 0 := by
    change (J.act i (f 0) (J.act i (f 1) (J.act i (f 2) (J.act i (f 3) J.vacuum)))).val = 0
    simp [hv]
  apply hne
  change W 4 (fun _ => i) F = wickSum (fun j k => W 2 (fun _ => i) (P j k))
  rw [hw 4 (fun _ => i) f F hF, hzero, hz]
  simp [wickSum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
