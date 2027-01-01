module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Unfold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel

/-! Remove the common spectral weight from the two terms. The
remainder is the extraction of a single bounded operator, independent
of the output depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

variable {P : Line V →L[ℝ] U} {S : U →L[ℝ] E} {b : E →L[ℝ] Line V}
    {Z : Line V →L[ℝ] Line V}

variable (hs : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (A j)) T)
    (hc : IsUnit C) (hu : IsUnit (system T F C r))
    (h : Separates (system T F C r) P)
    (h₀ : IsUnit (now P (stream T F C r) S))
    (h₁ : IsUnit (previous P (stream T F C r) S))

def output (ρ : ℝ) (R : Line E →L[ℝ] Line E) (S : U →L[ℝ] E) : U →L[ℝ] E :=
  (1 - extract ρ 0 R).comp S

theorem rescale (ρ : ℝ) (R : Line E →L[ℝ] Line E) (S : U →L[ℝ] E)
    (M : U →L[ℝ] U) (n : ℕ) (z : U) :
    (ρ⁻¹)^n • (S ((M^n) z) - R (Line.atom (S ((M^n) z))) 0) =
      output ρ R S (((ρ⁻¹ • M)^n) z) := by
  rw [smul_pow,_root_.smul_apply,map_smul]
  refine congrArg ((ρ⁻¹)^n • ·) ?_
  rw [output,ContinuousLinearMap.comp_apply,_root_.sub_apply,extract_apply,
    pow_zero,one_smul,Nat.cast_zero]
  rfl

include hs hc hu h h₀ h₁ in
theorem decompose (ρ : ℝ) (n : ℕ) :
    let w := stream T F C r
    let R := feedback T F C r
    (ρ⁻¹)^n • renewal A F C⁻¹ʳ r n = extract ρ n R +
      (output ρ R S).comp (((ρ⁻¹ • transfer P w S)^n).comp (start P w S)) := by
  intro w R
  ext1 x
  rw [_root_.smul_apply,_root_.add_apply,extract_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    unfold_renewal hs hc hu h h₀ h₁,smul_add]
  exact congrArg ((ρ⁻¹)^n • R (Line.atom x) n + ·)
    (rescale ρ R S (transfer P w S) n (start P w S x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
