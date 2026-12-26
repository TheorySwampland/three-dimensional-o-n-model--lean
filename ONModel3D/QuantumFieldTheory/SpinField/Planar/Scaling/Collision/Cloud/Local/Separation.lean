module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Separation.Event

/-! Averaged separation estimates for both signs of a magnetic word.
The two occurrences of a pair are sampled independently even when they
have the same window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)

private theorem sample_majorant {L : List Dose} (hL : Probability L)
    {f g : List Site → ℝ} {ε C c : ℝ}
    (h : ∀ p, Picks L p → |f p - c| ≤ ε + C * g p) :
    |sample L f - c| ≤ ε + C * sample L g := by
  have he := abs_sample_le hL.pos (fun p => f p - c)
  rw [sample_sub,sample_const hL] at he
  refine he.trans ((sample_mono hL.pos (g := fun p => ε + C * g p) h).trans_eq ?_)
  rw [sample_add,sample_const hL,sample_const_mul]

theorem sample_pair_close_near {n : ℕ} {ρ δ : ℝ} {P N : List Dose}
    (hP : Probability P) (hN : Probability N) (hδ : 0 ≤ δ)
    (h : (P ++ N).Pairwise (fun w v => near n ρ w v ≤ δ))
    {ε C c : ℝ} {f : List Site → List Site → ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hall : ∀ p q, Picks P p → Picks N q → |f p q - c| ≤ C)
    (hgood : ∀ p q, Picks P p → Picks N q →
      (p ++ q).Pairwise (fun i j => ρ ≤ dist (point n i) (point n j)) → |f p q - c| ≤ ε) :
    |sample P (fun p => sample N (fun q => f p q)) - c| ≤
      ε + C * (((P ++ N).length : ℝ)^2 * δ) := by
  have he := separation_near (hP.append hN) hδ h
  rw [sample_append] at he
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hC))
  refine sample_majorant hP fun p hp => sample_majorant hN fun q hq => ?_
  by_cases hr : (p ++ q).Pairwise (fun i j => ρ ≤ dist (point n i) (point n j))
  · rw [ite_eq_left hr,mul_zero,add_zero]
    exact hgood p q hp hq hr
  · rw [ite_eq_right hr,mul_one]
    exact (hall p q hp hq).trans (le_add_of_nonneg_left hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
