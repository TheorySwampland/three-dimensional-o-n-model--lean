module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Forward

/-! Both signs of the integer period are tested on one pair
of bounded sequences. Discounting by the absolute period count
lets all indices use one analytic neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {θ : ℝ} {L : B}

def charges (θ : ℝ) (L : B) : Flow.Seq B × Flow.Seq B :=
  (θ • positive_charge θ L, θ • negative_charge θ L)

def chargeAt (p : ℤ) : Flow.Seq B × Flow.Seq B →L[ℝ] B :=
  match p with
  | .ofNat 0 => 0
  | .ofNat (k+1) => (Flow.Seq.eval k).comp (ContinuousLinearMap.fst ℝ _ _)
  | .negSucc k => (Flow.Seq.eval k).comp (ContinuousLinearMap.snd ℝ _ _)

theorem chargeAt_bound (p : ℤ) (z : Flow.Seq B × Flow.Seq B) :
    ‖chargeAt p z‖ ≤ ‖z‖ := by
  cases p with
  | ofNat k =>
    cases k with
    | zero =>
      change ‖(0:B)‖ ≤ _
      exact (norm_zero.trans_le (norm_nonneg _))
    | succ k => exact (z.1.norm_apply k).trans (norm_fst_le z)
  | negSucc k => exact (z.2.norm_apply k).trans (norm_snd_le z)

variable [CompleteSpace B]

theorem charges_apply (hθ : |θ| * ‖(1:B)‖ < 1) (hp : |θ| * ‖L‖ < 1)
    (hm : |θ| * ‖L⁻¹ʳ‖ < 1) (hu : IsUnit L) (n : ℤ) :
    chargeAt n (charges θ L) = θ^n.natAbs • geometric L n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change (0:B) = θ^0 • ∑ i ∈ range 0, L^i
      rw [sum_range_zero,smul_zero]
    | succ k =>
      change θ • positive_charge θ L k =
        θ^(k+1) • geometric L (.ofNat (k+1))
      rw [positive_apply hθ hp,smul_smul,pow_succ']
  | negSucc k =>
    change θ • negative_charge θ L k = θ^(k+1) • geometric L (.negSucc k)
    rw [negative_apply hθ hm hu,smul_smul,pow_succ']

theorem charges_analytic (hp : |θ| * ‖L‖ < 1) (hm : |θ| * ‖L⁻¹ʳ‖ < 1)
    (hu : IsUnit L) : AnalyticAt ℝ (charges θ) L :=
  ((positive_analytic hp).const_smul (c := θ)).prod ((negative_analytic hm hu).const_smul (c := θ))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
