module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! Geometry of the magnetic weights in lattice coordinates. The radial
cutoff uses the Euclidean norm, while support cubes are measured in
the lattice supremum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n j : ℕ} {b : Spacing} {bottom : Bool} {x y : Site}
    {i k : Fin n} {R : ℝ}

theorem position_distance (b : Spacing) (x y : Site) :
    ‖position b x - position b y‖ = b.val * ‖y - x‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y x]
  exact dist_sample_site b x y

theorem near_site (h : shellCut j bottom (position b x - position b y) ≠ 0) :
    b.val * ‖y - x‖ ≤ 2 * shellSize j := by
  rw [← position_distance]
  exact (Collision.norm_le_radius _).trans (shellCut_near h).le

theorem clear_site (h : legCut j false i k (position b x - position b y) ≠ 0) :
    shellSize j / 4 < b.val * ‖y - x‖ := by
  have he := (legCut_far h).trans_le (Collision.Ring.radius_le_two_norm _)
  rw [shellSize_succ, position_distance] at he
  linarith only [he]

theorem clear_of_weight {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    (i : Fin n) (h : ∀ k y, y ∈ Y k → g k y ≠ 0 →
      legCut j bottom i k (position b x - position b y) ≠ 0) :
    Clear b j bottom x Y g := by
  rintro rfl k y hy hn
  exact clear_site (h k y hy hn)

/-- Replace the test of the active leg by its value at the stress center. -/
def frozenWeight (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin n) (x : Site) (k : Fin n) (y : Site) : ℝ :=
  legCut j bottom i k (position b x - position b y) *
    (if k = i then f k (position b x) (l k) else f k (position b y) (l k))

/-- Exclude the comparison cube from all these magnetic windows. -/
def cutWeight (r : ℕ) (x : Site) (g : Fin n → Site → ℝ) (k : Fin n) (y : Site) : ℝ :=
  if y - x ∈ box (8 * r) then 0 else g k y

/-- The frozen leg is kept while all other windows are cut at the common wall. -/
def isolatedWeight (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin n) (x : Site) (r : ℕ) (k : Fin n) (y : Site) : ℝ :=
  if k = i then frozenWeight b f l j bottom i x k y
  else cutWeight r x (fun t v => f t (position b v) (l t)) k y

theorem cutWeight_bound {g : Fin n → Site → ℝ} {r : ℕ} :
    |cutWeight r x g i y| ≤ |g i y| := by
  unfold cutWeight
  split
  · rw [abs_zero]
    exact abs_nonneg _
  · exact le_rfl

theorem cutWeight_outside {g : Fin n → Site → ℝ} {r : ℕ}
    (h : cutWeight r x g i y ≠ 0) : y - x ∉ box (8 * r) :=
  fun hm => h (ite_eq_left hm)

theorem cutWeight_beyond (r : ℕ) (x : Site) (Y : Fin n → Finset Site)
    (g : Fin n → Site → ℝ) : Beyond r x Y (cutWeight r x g) :=
  fun _ _ _ h => cutWeight_outside h

theorem site_of_cut {r : ℕ} (h : y - x ∈ box (8*r)) :
    b.val * ‖y - x‖ ≤ 8 * (b.val * r) := by
  have hn : ‖y - x‖ ≤ 8 * (r : ℝ) := by exact_mod_cast mem_box_norm.mp h
  exact (mul_le_mul_of_nonneg_left hn b.property.le).trans_eq (mul_left_comm _ _ _)

theorem site_out_of_cut {r : ℕ} (h : y - x ∉ box (8*r)) :
    8 * (b.val * r) < b.val * ‖y - x‖ := by
  have hn : 8 * (r : ℝ) < ‖y - x‖ := by
    by_contra! hh
    exact h (mem_box_norm.mpr (by exact_mod_cast hh))
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left hn b.property

theorem legCut_abs (j : ℕ) (bottom : Bool) (i k : Fin n) (v : Point 2) :
    |legCut j bottom i k v| ≤ 1 := by
  have h := legCut_mem_Icc j bottom i k v
  exact (abs_of_nonneg h.1).trans_le h.2

theorem legCut_one (hk : k ≠ i) (h : 2 * shellSize j ≤ b.val * ‖y - x‖) :
    legCut j bottom i k (position b x - position b y) = 1 := by
  rw [← position_distance] at h
  have ht := h.trans (Collision.norm_le_radius _)
  have ht' := (mul_le_mul_of_nonneg_left (shellSize_anti (Nat.le_succ j)) zero_le_two).trans ht
  simp only [legCut, ite_eq_right hk, stagedCut, innerCut, radialCut_one_of_le ht,
    radialCut_one_of_le ht', ite_self]

theorem isolated_eq_outside {f : Fin n → SpinTest 2} {l : Fin n → Fin 2} {r : ℕ}
    (hr : shellSize j ≤ b.val * r) (h : y - x ∉ box (8*r)) :
    isolatedWeight b f l j bottom i x r k y = frozenWeight b f l j bottom i x k y := by
  unfold isolatedWeight
  split
  · rfl
  · rename_i hk
    have hh := site_out_of_cut (b := b) h
    have hp := shellSize_pos j
    have he : 2 * shellSize j ≤ b.val * ‖y - x‖ := by linarith only [hr, hh, hp]
    simp only [cutWeight, ite_eq_right h, frozenWeight, ite_eq_right hk,
      legCut_one hk he, one_mul]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
