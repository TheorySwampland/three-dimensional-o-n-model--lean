module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Plane

/-! A finite physical secant of a tensor column, measured by
the actual plane reflection at positive distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Visible.Spin (Family)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)
    {R r a b c : Spacing} (ha : Insertion.Radial.Regular a.val)
    {h B : ℝ} (X : Family (Ambient Q)) (j : Fin 3)

def jump (h : ℝ) : Ambient Q :=
  ∑ i, (shift s (h • QFTInfra.CFT.axis i) (X i j) - X i j)

def price (Q : FieldLaw 2) (Δ : ℝ) (R r : Spacing) (ha : Insertion.Radial.Regular a.val) :=
  ∑ i, ‖speed (Q := Q) (Δ := Δ) R ha i‖ * ‖speed (Q := Q) (Δ := Δ) r ha i‖

theorem jump_error (hr : r.val = R.val * a.val) (hc : c.val = r.val * a.val)
    (hl : ∀ i j, X i j ∈ interior Q 0 b) (hn : ∀ i j, ‖X i j‖ ≤ B)
    (hh : 0 ≤ h) (hb : b.val + h ≤ c.val) :
    ‖read s R (jump s X j h) - h • ∑ i,
      speed (Q := Q) (Δ := Δ) R ha i (read s r (X i j))‖ ≤ price Q Δ R r ha * B * h^2 := by
  rw [jump,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib,price,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let x : interior Q 0 b := ⟨_,hl i j⟩
  refine (slope s ha i hr hc x hh hb).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show ‖x‖ ≤ B from hn i j) (by positivity)) (sq_nonneg _)

theorem jump_plane (hl : ∀ i j, X i j ∈ interior Q 0 b)
    (hh : 0 ≤ h) (hb : b.val + h ≤ R.val) :
    Real.sqrt |⟪jump s X j h,plane s hw 2 R.val (jump s X j h)⟫| ≤
      ‖read s R (jump s X j h)‖ := by
  have ht : jump s X j h ∈ interior Q 0 R := by
    refine Submodule.sum_mem _ (fun i _ => Submodule.sub_mem _ ?_ ?_)
    · exact moved_inside s i hh hb ⟨_,hl i j⟩
    exact Shear.Net.Law.localSpace_mono _ _ ((le_add_of_nonneg_right hh).trans hb) (hl i j)
  let Y : interior Q 0 R := ⟨_,ht⟩
  refine (Real.sqrt_le_sqrt (plane_le s hw 2 (ρ := R.val) le_rfl Y)).trans_eq ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact (congrArg norm (read_ball s R Y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
