module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Compare any individual template pattern at its own price and then enlarge to the common length bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Finset MeasureTheory TreeJet TreeJet.Replace
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Dose.Prediction (Clear)
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Meet.Marker (word mix rest)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {μ : ProbabilityMeasure Ω} {H : Observable} {m : ℕ} {C D η : ℝ}
    {I : Type} [Fintype I] {z : I → Site} {l : I → ℕ} {f g : I → Observable}


variable {k n : ℕ}

theorem inside_price (h : Frame μ z l f g D η)
    (hd : 1 ≤ D) (he : 0 ≤ η) (hc : Cost C) (hC : 0 < C)
    (hn : 0 < n) (hr : ∀ i, 2 * l i ≤ n)
    (hi : ∀ i, tile z l i ⊆ box (n-1)) (hk : Fintype.card I ≤ k) :
    prediction (word univ (localize z f) - word univ (localize z g)) n ≤
      k * (C * η * D^k) := by
  let t := (@univ I _).card
  have ht : t ≤ k := card_univ.trans_le hk
  exact (h.inner _ hd hc hC hn hr hi).trans
    (mul_le_mul (Nat.cast_le.mpr ht)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd ht) (by positivity))
        (by positivity) (Nat.cast_nonneg _))

theorem outside_price (h : Frame μ z l f g D η)
    (hμ : IsFreeBoundaryState betaChi μ) (he : 0 ≤ η) (hC : 0 < C) (hc : CutPrice C)
    (hz : ClearAt z l m) (hh : IsBoundedObservable H) (hs : DependsOn H (box m : Set Site))
    (hk : Fintype.card I ≤ k) :
    |∫ σ, (word univ (localize z f) - word univ (localize z g)) σ * H σ ∂μ.toMeasure| ≤
      k*(C*(C*η*(max 1 (C*D))^k))*prediction H m := by
  rw [h.split univ hh]
  refine (comparison_price (comparison_of_frame h) hμ hC hc hz hh hs).trans
    (mul_le_mul_of_nonneg_right ?_ (prediction_nonneg ..))
  have hm := le_max_left 1 (C*D)
  refine mul_le_mul (Nat.cast_le.mpr hk) ?_ (by positivity) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hm hk) (by positivity)) hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
