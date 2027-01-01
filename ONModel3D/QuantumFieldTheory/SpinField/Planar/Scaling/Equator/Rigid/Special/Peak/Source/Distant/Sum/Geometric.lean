module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Sum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum in reciprocal radius, starting outside the finite set. The
same calculation applies to two centers with bounded overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Metric Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame dyadicCost dyadicCost_ge dyadic)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {F : Frame} {D : Finset Site} {x : Point 2} {R δ K C T u v : ℝ}
    {y : Site → ℝ} {f : Site → ℝ}

theorem exterior_sum (hc : Enclosed F y C) (hC : 0 ≤ C) (hK : 0 ≤ K) (hd : 0 < δ)
    (hf : ∀ z ∈ D, |f z| ≤ K * bulk F * y z ^(-3-δ)) (ht : 1 ≤ T)
    (hy : ∀ z ∈ D, T ≤ y z) :
    |∑ z ∈ D, f z| ≤ K*C*8 * dyadicCost δ * T^(-δ) := by
  obtain ⟨B,hB⟩ := ((D.finite_toSet.image y).bddAbove)
  let R := max B T + 1
  have hp := zero_lt_one.trans_le ht
  have hr : T ≤ R := (le_max_right ..).trans (le_add_of_nonneg_right one_pos.le)
  have hu := hp.trans_le hr
  have h₀ : outerSet D y R⁻¹ = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,hh⟩ := Finset.mem_filter.mp hz
    rw [inv_inv] at hh
    have he : y z ≤ B := hB (mem_image_of_mem y (show z ∈ (D : Set Site) from hz))
    exact (lt_add_one (max B T)).not_ge (hh.trans (he.trans (le_max_left ..)))
  have h₁ : outerSet D y T⁻¹ = D := by
    unfold outerSet
    simp only [inv_inv,Finset.filter_true_of_mem hy]
  have hs : R⁻¹ ≤ T⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hp hr
  have he := dyadic (inv_pos.mpr hu) hs hd (by positivity : 0 ≤ K*C*8)
    (fun v => ∑ z ∈ outerSet D y v, f z)
    (fun _ _ h₁ h₂ h₃ => ring_sum hc hC hK hd hf ((inv_pos.mpr hu).trans_le h₁)
      h₂ (h₃.trans (inv_le_one_of_one_le₀ ht)))
  rwa [h₀,h₁,Finset.sum_empty,zero_sub,abs_neg,← rpow_neg_eq_inv_rpow] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
