module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The endpoint weight in a ball of radius t has mass O(r t²) at every center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open StatisticalMechanics Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {x y : Site} {r t m : ℕ} {p A : ℝ} {V : Finset Site}
variable {S : Finset Site} {c : Site} {R : Finset (Site × Site)}

theorem radius_mono (h : t ≤ r) (S : Finset Site) (x : Site) :
    radius t S x ≤ radius r S x := by
  have hm : radius r S x ∈ distances r S x := min'_mem _ _
  rcases mem_insert.mp hm with he|he
  · exact ((radius_le t S x).trans h).trans_eq he.symm
  obtain ⟨y,hy,he⟩ := mem_image.mp he
  exact (radius_dist t x hy).trans_eq he

theorem ratio_mono (ht : 1 ≤ t) (h : t ≤ r) (S : Finset Site) (x : Site) :
    ratio t S x ≤ ratio r S x := by
  by_cases hx : x ∈ S
  · simp [ratio,hx]
  have hm : radius t S x ∈ distances t S x := min'_mem _ _
  rcases mem_insert.mp hm with he|he
  · refine le_trans ?_ (ratio_one (ht.trans h) S x)
    rw [ratio,ite_eq_right hx,he]
    exact (div_le_one (by positivity)).mpr (le_max_right ..)
  obtain ⟨y,hy,he⟩ := mem_image.mp he
  have hd := le_antisymm (radius_mono h S x) ((radius_dist r x hy).trans_eq he)
  rw [ratio,ratio,ite_eq_right hx,ite_eq_right hx,hd]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem ratio_scale (ht : 1 ≤ t) (h : t ≤ r) (S : Finset Site) (x : Site) :
    ratio r S x ≤ (r:ℝ)/t * ratio t S x := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  rw [ratio,ratio]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,ite_eq_left hx,mul_one]
    exact (one_le_div hp).mpr (Nat.cast_le.mpr h)
  rw [ite_eq_right hx,ite_eq_right hx,← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (max_le_max le_rfl (Nat.cast_le.mpr (radius_mono h S x)))

theorem face_scale (ht : 1 ≤ t) (h : t ≤ r) (S : Finset Site) (x : Site) :
    root r S x ^ 13 ≤ (r:ℝ)/t * root t S x ^ 13 := by
  have hr := ht.trans h
  have hp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hw := zero_le_one.trans (ratio_one ht S x)
  have he := Real.rpow_le_rpow_of_exponent_le ((one_le_div hp).mpr (Nat.cast_le.mpr h))
    (by norm_num : (13/14:ℝ) ≤ 1)
  rw [Real.rpow_one] at he
  rw [root_face hr,root_face ht]
  refine le_trans (Real.rpow_le_rpow (zero_le_one.trans (ratio_one hr ..))
    (ratio_scale ht h S x) (by norm_num)) ?_
  rw [Real.mul_rpow (by positivity) hw]
  exact mul_le_mul_of_nonneg_right he (by positivity)

def density (k : ℕ) : ℝ := 125 + 4500 * k

theorem density_pos (k : ℕ) : 0 < density k := by unfold density; positivity

theorem volume (ht : 1 ≤ t) (h : t ≤ r) (x : Site) (V : Finset Site) (R : Finset (Site × Site)) :
    (∑ y ∈ near x t V, root r (R.biUnion rect) y ^ 13) ≤ density R.card * r * (t:ℝ)^2 := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  refine (sum_le_sum fun y _ => face_scale ht h (R.biUnion rect) y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (root_sum ht (near_subset x t V) R)
    (by positivity : 0 ≤ (r:ℝ)/t)).trans_eq ?_
  unfold density
  field_simp

theorem cover (hv : V ⊆ move c (box (7*r))) : V ⊆ move c (box (2*(4*r))) := by
  intro z hz
  exact in_cube.mpr ((in_cube.mp (hv hz)).trans (Nat.cast_le.mpr (by omega)))

theorem face_total (hr : 1 ≤ r) (hv : V ⊆ move c (box (7*r))) (R : Finset (Site × Site)) :
    (∑ x ∈ V, root r (R.biUnion rect) x ^ 13) ≤ 64 * density R.card * (r:ℝ)^3 := by
  have ht : 1 ≤ 4*r := by omega
  refine le_trans ?_ ((root_sum ht (cover hv) R).trans_eq ?_)
  · refine sum_le_sum fun x _ => ?_
    rw [root_face ht,root_face hr]
    exact Real.rpow_le_rpow (zero_le_one.trans (ratio_one hr ..))
      (ratio_mono hr (by omega) _ x) (by norm_num)
  unfold density
  push_cast
  ring

def faceCost (k : ℕ) := (64 + factor 2 (3/2)) * density k

def pureCost (p : ℝ) := 8000 + 125 * factor 3 p

theorem faceCost_pos (k : ℕ) : 0 < faceCost k := by
  have hf := zero_lt_one.trans_le (factor_one (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (3/2:ℝ) < (↑(2:ℕ) : ℝ)))
  exact mul_pos (by positivity) (density_pos k)

theorem pureCost_pos (hp : 0 ≤ p) (hp' : p < 3) : 0 < pureCost p := by
  have hf := zero_lt_one.trans_le (factor_one (m := 3) hp (by simpa using hp'))
  unfold pureCost
  positivity

theorem total_bound (hr : 1 ≤ r) (hv : V ⊆ move c (box (7*r))) :
    (V.card:ℝ) ≤ 8000 * (r:ℝ)^3 := by
  refine (site_count (by omega) (cover hv)).trans_eq ?_
  push_cast
  ring

theorem face_row (hr : 1 ≤ r) (hv : V ⊆ move c (box (7*r))) (R : Finset (Site × Site)) (x : Site) :
    ∑ y ∈ V, root r (R.biUnion rect) y ^ 13 * proximity r x y ^ (3/2:ℝ) ≤
      faceCost R.card * (r:ℝ)^3 := by
  have hd := density_pos R.card
  refine (row_sum (m := 2) (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)
    (by positivity : 0 ≤ density R.card * (r:ℝ))
    (fun y => pow_nonneg (zero_le_one.trans (root_one hr (R.biUnion rect) y)) 13)
    (fun _ ht h => volume ht h x V R) hr).trans ?_
  exact (add_le_add (face_total hr hv R) le_rfl).trans_eq (by unfold faceCost; ring)

theorem pure_row (hr : 1 ≤ r) (hv : V ⊆ move c (box (7*r))) (x : Site)
    (hp : 0 ≤ p) (hp' : p < 3) :
    ∑ y ∈ V, proximity r x y ^ p ≤ pureCost p * (r:ℝ)^3 := by
  have he := row_sum (x := x) (V := V) (m := 3) hp (by simpa using hp') (by norm_num : (0:ℝ) ≤ 125)
    (fun _ => zero_le_one) (fun t ht _ => by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using site_count ht (near_subset x t V)) hr
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at he
  exact he.trans ((add_le_add (total_bound hr hv) le_rfl).trans_eq (by unfold pureCost; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
end
