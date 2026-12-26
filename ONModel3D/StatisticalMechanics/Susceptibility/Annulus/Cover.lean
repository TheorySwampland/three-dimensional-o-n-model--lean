module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Envelope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Remote

/-! Retain the full correlation in the prescribed box. Outside it the
inverse-radius bound can be used with a cubic weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open Finset
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open PhaseDiagram.Decay.Far (box_radial rad_eq_radius)

def cover (G : Site → ℝ) (R : ℕ) (u Q : ℝ) (x : Site) : ℝ :=
  (if x ∈ box R then G x else 0) + envelope u Q (rad x)

variable {G : Site → ℝ} {R : ℕ} {u Q : ℝ}

theorem cover_nonneg (hG : ∀ x, 0 ≤ G x) (hu : 0 ≤ u) (hQ : 0 < Q) (R : ℕ) (x : Site) :
    0 ≤ cover G R u Q x :=
  add_nonneg (ite_nonneg (hG x) le_rfl) (envelope_nonneg hu hQ (Nat.cast_nonneg _))

theorem le_cover (hG : ∀ x, 0 ≤ G x) (hu : 0 ≤ u) (hQ : 0 < Q)
    (he : ∀ x ∉ box R, G x ≤ u / rad x) (x : Site) :
    G x ≤ cover G R u Q x * (max 1 ((rad x : ℝ) / Q)) ^ 3 := by
  by_cases hx : x ∈ box R
  · refine le_trans ?_ (le_mul_of_one_le_right (cover_nonneg hG hu hQ R x)
      (one_le_pow₀ (le_max_left _ _)))
    rw [cover, ite_eq_left hx]
    exact le_add_of_nonneg_right (envelope_nonneg hu hQ (Nat.cast_nonneg _))
  rw [cover, ite_eq_right hx, zero_add]
  have hr := lt_of_not_ge (mt mem_box_iff.mpr hx)
  exact (he x hx).trans (inverse_le_envelope hu hQ (Nat.one_le_cast.mpr (by omega)))

theorem cover_sum (hG : ∀ x, 0 ≤ G x) (hu : 0 ≤ u) (hQ : 0 < Q) (R M : ℕ) :
    ∑ x ∈ box M, cover G R u Q x ≤ (∑ x ∈ box R, G x) + 1404 * u * Q ^ 2 := by
  unfold cover
  rw [sum_add_distrib, ← sum_filter]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg
    (fun _ hx => (mem_filter.mp hx).2) (fun x _ _ => hG x)) ?_
  simp only [rad_eq_radius]
  refine (box_radial (g := fun r => envelope u Q r)
    (fun _ => envelope_nonneg hu hQ (Nat.cast_nonneg _)) M).trans ?_
  exact (mul_le_mul_of_nonneg_left (envelope_sum hu hQ (M + 1))
    (by norm_num : (0 : ℝ) ≤ 26)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
end
