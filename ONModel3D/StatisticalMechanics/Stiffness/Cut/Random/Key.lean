module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Carve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Near the frontier of the random set the threshold is close to the local height,
and moving one parameter includes or removes a whole cube,
continuity/scalar-variance/mass.md, (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset
open Directional (adjacent)

variable {J M n : ℕ} {j : Fin (J + 1)} {x : Site} {ξ : Label J M → ℝ} {z T : ℝ}

/-- The parameter whose bump covers the cube around `x`. -/
def key (j : Fin (J + 1)) (x : Site) (hx : x ∈ box (2 * M)) : Label J M :=
  (j, ⟨pick j x, pick_mem_box j hx⟩)

theorem crest_single (a : Label J M) (h : ℝ) (y : Site) :
    crest (ξ + Pi.single a h) y = crest ξ y + cap a.1 a.2 y * h := by
  have : relief (ξ + Pi.single a h) y = relief ξ y + cap a.1 a.2 y * h := by
    simp only [relief, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
      fun h => (h (Finset.mem_univ a)).elim, Pi.single_eq_same]
  rw [crest, this, crest, add_assoc]

/-- The room between the surface and the two ends of the band. -/
def HasRoom (J n : ℕ) (T : ℝ) : Prop :=
  0 ≤ T ∧ (2:ℝ) ^ (J + 1) * T + 6 * 2 ^ J + 3 ≤ n / 12

section Near

variable (hroom : HasRoom J n T) (hT : ∀ a, |ξ a| ≤ width a * T)
  (hz : z ∈ Set.Icc ((n:ℝ) / 3) (2 * n / 3))
include hroom hT hz

theorem rim_of_mem_carve (h : x ∈ carve n z ξ) : (n:ℤ) ≤ 4 * rim M x := by
  have h1 := abs_le.mp (abs_relief_le hT hroom.1 x)
  have h2 := hroom.2
  have h3 : (0:ℝ) < 2 ^ J := by positivity
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  suffices (n:ℝ) ≤ 4 * rim M x by exact_mod_cast this
  rcases (mem_carve.mp h).2 with h | h
  · have h : (n:ℝ) ≤ rim M x := by exact_mod_cast h
    linarith only [h, hn]
  · unfold crest at h
    linarith only [h, h1.2, h2, h3, hz.1]

theorem mem_carve_of_rim (h : 3 * (n:ℤ) ≤ 4 * rim M x) : x ∈ carve n z ξ := by
  have h1 := abs_le.mp (abs_relief_le hT hroom.1 x)
  have h2 := hroom.2
  have h3 : (0:ℝ) < 2 ^ J := by positivity
  have h4 : 3 * (n:ℝ) ≤ 4 * rim M x := by exact_mod_cast h
  refine mem_carve.mpr ⟨by omega, .inr ?_⟩
  unfold crest
  linarith only [h4, h1.1, h2, h3, hz.2]

/-- Near the frontier the threshold is the local height up to the slope. -/
theorem near_carve (h : IsNear (carve n z ξ) x (2 * 2 ^ (j : ℕ))) :
    ∀ y ∈ cell x (2 * 2 ^ (j : ℕ)), 0 ≤ rim M y ∧ rim M y < n ∧
      |crest ξ y - z| ≤ 10 * steep ξ x (2 * 2 ^ (j : ℕ) + 1) * 2 ^ (j : ℕ) := by
  obtain ⟨y₀, hf, hy₀⟩ := h
  obtain ⟨hm, y₁, ha, hn₁⟩ := Finset.mem_filter.mp hf
  have hc := mem_cell_of_adjacent ha
  have hr := rim_le_of_mem_cell (M := M) hc
  have hr' := rim_le_of_mem_cell (M := M) (mem_cell_comm.mp hc)
  have h2 := hroom.2
  have hJ : (2:ℝ) ^ (j : ℕ) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ j.isLt)
  have hj : (1:ℝ) ≤ 2 ^ (j : ℕ) := one_le_pow₀ (by norm_num)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have b0 := abs_le.mp (abs_relief_le hT hroom.1 y₀)
  have b1 := abs_le.mp (abs_relief_le hT hroom.1 y₁)
  have r0 : (n:ℝ) / 4 + 5 * 2 ^ J + 2 ≤ rim M y₀ := by
    rcases (mem_carve.mp hm).2 with h | h
    · have h : (n:ℝ) ≤ rim M y₀ := by exact_mod_cast h
      have : (0:ℝ) ≤ 2 ^ (J + 1) * T := mul_nonneg (by positivity) hroom.1
      linarith only [h, h2, hJ, hj, this, hn]
    · unfold crest at h
      linarith only [h, h2, b0.2, hz.1, hJ, hj]
  have hr1 : (rim M y₀ : ℝ) - 1 ≤ rim M y₁ := by exact_mod_cast hr
  have hr1' : (rim M y₁ : ℝ) - 1 ≤ rim M y₀ := by exact_mod_cast hr'
  have r1 : 0 ≤ rim M y₁ := by
    have : (0:ℝ) ≤ rim M y₁ := by linarith only [r0, hr1, hJ, hj, hn]
    exact_mod_cast this
  rw [mem_carve, not_and, not_or, not_le, not_le] at hn₁
  have c1 := (hn₁ r1).2
  have r2 : (rim M y₁ : ℝ) ≤ 3 * n / 4 - 6 * 2 ^ J - 3 := by
    have := c1
    unfold crest at this
    linarith only [this, b1.1, h2, hz.2]
  have c0 : z ≤ crest ξ y₀ := by
    refine (mem_carve.mp hm).2.resolve_left fun h => ?_
    have h : (n:ℝ) ≤ rim M y₀ := by exact_mod_cast h
    linarith only [h, r2, hr1, hJ, hj, hn]
  intro y hy
  have hd : y ∈ cell y₀ (4 * 2 ^ (j : ℕ)) := mem_cell.mpr fun k => by
    have e1 := mem_cell.mp hy k
    have e2 := mem_cell.mp hy₀ k
    rw [abs_le] at e1 e2 ⊢
    push_cast at e1 e2 ⊢
    constructor <;> omega
  have s1 := rim_le_of_mem_cell (M := M) hd
  have s2 := rim_le_of_mem_cell (M := M) (mem_cell_comm.mp hd)
  have s1' : (rim M y₀ : ℝ) - 4 * 2 ^ (j : ℕ) ≤ rim M y := by exact_mod_cast s1
  have s2' : (rim M y : ℝ) - 4 * 2 ^ (j : ℕ) ≤ rim M y₀ := by exact_mod_cast s2
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) ≤ rim M y := by linarith only [r0, s1', hJ, hj, hn]
    exact_mod_cast this
  · have : (rim M y : ℝ) < n := by linarith only [r2, hr1, s2', hJ, hj, hn]
    exact_mod_cast this
  · let k := 2 * 2 ^ (j : ℕ) + 1
    have m0 : y₀ ∈ cell x k := cell_mono x (Nat.le_succ _) hy₀
    have m1 : y₁ ∈ cell x k := mem_cell.mpr fun i => by
      have e1 := mem_cell.mp hy₀ i
      have e2 := mem_cell.mp hc i
      rw [abs_le] at e1 e2 ⊢
      push_cast [k] at e1 e2 ⊢
      constructor <;> omega
    have t1 := abs_le.mp (abs_crest_sub_le (ξ := ξ) m0 m1 hc)
    have t2 := abs_le.mp (abs_crest_sub_le (ξ := ξ) m0 (cell_mono x (Nat.le_succ _) hy) hd)
    have hs : (0:ℝ) ≤ steep ξ x k := Nat.cast_nonneg _
    have t3 := mul_le_mul_of_nonneg_left hj hs
    push_cast at t1 t2
    rw [abs_le]
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3, c0, c1]

/-- One parameter includes or removes the whole cube. -/
theorem carve_key (hx : x ∈ box (2 * M)) (h : IsNear (carve n z ξ) x (2 * 2 ^ (j : ℕ))) :
    carve n z ξ ∪ cell x (2 * 2 ^ (j : ℕ)) ⊆ carve n z (ξ + Pi.single (key j x hx)
      (352 * (steep ξ x (2 * 2 ^ (j : ℕ) + 1) : ℝ) * 2 ^ (j : ℕ))) ∧
    carve n z (ξ - Pi.single (key j x hx)
      (352 * (steep ξ x (2 * 2 ^ (j : ℕ) + 1) : ℝ) * 2 ^ (j : ℕ))) ⊆
        carve n z ξ \ cell x (2 * 2 ^ (j : ℕ)) := by
  have hnear := near_carve hroom hT hz h
  let κ := steep ξ x (2 * 2 ^ (j : ℕ) + 1)
  let H : ℝ := 352 * κ * 2 ^ (j : ℕ)
  have hκ : (1:ℝ) ≤ κ := by exact_mod_cast one_le_steep ξ x _
  have hH : 0 < H := by positivity
  have hκj : (0:ℝ) < κ * 2 ^ (j : ℕ) := by positivity
  have hs := single_nonneg (key j x hx) hH.le
  have hcap {y : Site} (hy : y ∈ cell x (2 * 2 ^ (j : ℕ))) :
      11 * (κ * 2 ^ (j : ℕ)) ≤ cap j (pick j x) y * H := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_cap_pick hy) hH.le)
    simp only [H]
    ring
  constructor
  · refine Finset.union_subset (carve_mono (le_add_of_nonneg_right hs)) fun y hy => ?_
    obtain ⟨h0, -, h2⟩ := hnear y hy
    refine mem_carve.mpr ⟨h0, .inr ?_⟩
    rw [crest_single]
    have h3 := hcap hy
    have h4 := (abs_le.mp h2).1
    change -(10 * (κ:ℝ) * 2 ^ (j : ℕ)) ≤ _ at h4
    change z ≤ crest ξ y + cap j (pick j x) y * H
    linarith only [h3, h4, hκj]
  · refine fun y hy => Finset.mem_sdiff.mpr ⟨carve_mono (sub_le_self _ hs) hy, fun hc => ?_⟩
    obtain ⟨-, h1, h2⟩ := hnear y hc
    have h3 := hcap hc
    have h4 := (abs_le.mp h2).2
    change _ ≤ 10 * (κ:ℝ) * 2 ^ (j : ℕ) at h4
    have h5 := (mem_carve.mp hy).2.resolve_left (not_le.mpr h1)
    rw [sub_eq_add_neg, ← Pi.single_neg, crest_single] at h5
    change z ≤ crest ξ y + cap j (pick j x) y * -H at h5
    linarith only [h3, h4, h5, hκj]

end Near

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
