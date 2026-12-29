module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transferring the logarithmic price to a triple enlargement of every
radius. Only a one-sided distortion of the gaps is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Weight

open Thermal.Dose.Forest
open Real

open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {x y : I → LatticeBond} {R K : ℕ}
  {r : I → ℝ} {a : ℝ}

theorem radius (hgap : ∀ i j, gap (y i) (y j) ≤ 3 * gap (x i) (x j)) (hr : Radius R K x r) :
    Radius R K y (fun i => 3*r i) := by
  intro i
  obtain ⟨hi,hc⟩ := hr i
  refine ⟨mul_pos (by norm_num) hi,fun hh => (hc (by linarith only [hh,hi])).trans ?_⟩
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hu,he,hq⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hu,he,(hgap i j).trans (mul_le_mul_of_nonneg_left hq (by norm_num))⟩

private theorem shift {d u : ℝ} (hR : 0 < R) (hd : 0 < d) (hu : 0 < u) (he : u ≤ 3*d) :
    height R d ≤ log 3 + height R u := by
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  refine max_le (add_nonneg hl (height_nonneg ..)) ?_
  rw [Real.log_div hp.ne' hd.ne']
  have hm := log_le_log hu he
  rw [Real.log_mul (by norm_num) hd.ne'] at hm
  refine le_trans ?_ (add_le_add_right (le_max_right 0 (log ((R:ℝ)/u))) _)
  rw [Real.log_div hp.ne' hu.ne']
  linarith only [hm]

theorem bound (hR : 0 < R) (ha : 0 ≤ a)
    (hgap : ∀ i j, gap (y i) (y j) ≤ 3 * gap (x i) (x j)) (hr : Radius R K x r)
    (s : Finset I) (p : ↥(sᶜ) → I) :
    Dose.Forest.weight R a s p x r ≤ (exp (2*a*log 3))^Fintype.card I *
      Dose.Forest.weight R a s p y (fun i => 3*r i) := by
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have hi (i : I) : edge R s p x i ≤ log 3 + edge R s p y i := by
    unfold edge
    split
    · exact shift hR (gap_pos ..) (gap_pos ..) (hgap _ _)
    · exact le_add_of_nonneg_left hl
  have hj (i : I) : height R (r i) ≤ log 3 + height R (3*r i) :=
    shift hR (hr i).1 (mul_pos (by norm_num) (hr i).1) le_rfl
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hv := Finset.sum_le_sum (s := s) (fun i _ => hj i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hu
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hv
  have hc := mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ Fintype.card I from
    Nat.cast_le.mpr (Finset.card_le_univ _)) hl
  rw [Dose.Forest.weight,Dose.Forest.weight,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hu hv) ha) ?_
  linarith only [mul_le_mul_of_nonneg_left hc ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Weight
end
