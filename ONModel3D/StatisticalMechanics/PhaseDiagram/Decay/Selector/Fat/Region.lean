module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Deep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Mirror

/-! Coarse cells, thin tubes and distance from the plane for the reflection estimate of
decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open Tube (gap)
open scoped Classical ENNReal Topology

variable {g₀ g b D a : ℕ} {x x' p : Cell} {y u : Space} {U : Finset Cell}

theorem mem_parts : x ∈ parts g₀ g p ↔ ∀ k, x k / 2 ^ (g - g₀) = p k := by
  rw [parts, Fintype.mem_piFinset]
  exact forall_congr' fun k => by rw [mem_Ico, Int.ediv_eq_iff_of_pos (by positivity)]

theorem self_mem_parts : x ∈ parts g g x := by simp [mem_parts]

theorem tube_subset_parts (ha : g₀ ≤ a) (hx : x ∈ parts g₀ g p) :
    tube g a x ⊆ parts g₀ g p := fun z hz => by
  rw [mem_parts] at hx ⊢
  intro k
  have hd : extent g a k ∣ 2 ^ (g - g₀) := by
    rw [extent]
    split_ifs <;> exact pow_dvd_pow 2 (by omega)
  obtain ⟨m, hm⟩ := hd
  have h1 (w : ℤ) : w / (2 ^ (g - g₀) : ℤ) = w / extent g a k / (m : ℤ) := by
    have h2 : (2 ^ (g - g₀) : ℤ) = extent g a k * (m : ℤ) := by exact_mod_cast hm
    rw [h2, Int.ediv_ediv_of_nonneg (Nat.cast_nonneg _)]
  rw [h1, mem_tube.mp hz k, ← h1, hx k]

theorem mem_cube : p ∈ cube D g ↔ ∀ k, -(D * 2 ^ g : ℕ) ≤ (p k : ℤ) ∧ p k < (D * 2 ^ g : ℕ) := by
  simp only [cube, Fintype.mem_piFinset, mem_Ico]

theorem mirror_cube (hx : x ∈ cube D g) : mirror x ∈ cube D g := by
  rw [mem_cube] at hx ⊢
  intro k
  have := hx k
  rw [mirror_apply]
  split_ifs <;> omega

theorem parts_cube (hg : g₀ ≤ g) (hp : p ∈ cube D g₀) (hx : x ∈ parts g₀ g p) :
    x ∈ cube D g := by
  rw [mem_cube] at hp ⊢
  intro k
  have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hx k)
  have h2 := hp k
  have h3 : ((D * 2 ^ g : ℕ) : ℤ) = (D * 2 ^ g₀ : ℕ) * (2 ^ (g - g₀) : ℤ) := by
    push_cast
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hg]
  have h4 : (0 : ℤ) ≤ 2 ^ (g - g₀) := by positivity
  rw [h3, ← neg_mul]
  refine ⟨(mul_le_mul_of_nonneg_right h2.1 h4).trans h1.1, h1.2.trans_le ?_⟩
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by omega) h4

theorem parts_half (hb : b ≤ g₀) (hg : g₀ ≤ g) (hp : p ∈ half D b g₀) (hx : x ∈ parts g₀ g p) :
    x ∈ half D b g := by
  obtain ⟨hp, h0⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨parts_cube hg hp hx, ?_⟩
  have h1 := (mem_Ico.mp (Fintype.mem_piFinset.mp hx 0)).2
  have h2 : p 0 + 1 + 2 ^ (g₀ - b) ≤ 0 := by omega
  have h3 := mul_nonpos_of_nonpos_of_nonneg h2 (by positivity : (0 : ℤ) ≤ 2 ^ (g - g₀))
  have h4 : (2 : ℤ) ^ (g - b) = 2 ^ (g₀ - b) * 2 ^ (g - g₀) := by rw [← pow_add]; congr 1; omega
  rw [h4]
  linarith

theorem tube_half (hb : b ≤ g₀) (hg : g₀ ≤ g) (ha : g₀ ≤ a) (hU : U ⊆ half D b g₀)
    (hx : x ∈ refine_cells g₀ g U) : tube g a x ⊆ half D b g := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
  exact fun _ hz => parts_half hb hg (hU hp) (tube_subset_parts ha hxp hz)

theorem gap_half (hx : x ∈ half D b g) (hx' : x' ∈ half D b g) :
    2 ≤ gap x (mirror x') ∧ 2 ^ (g - b) ≤ gap x (mirror x') := by
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hx').2
  have h3 := natAbs_le_gap x (mirror x') 0
  rw [mirror_apply, ite_eq_left rfl] at h3
  have h4 : (2 : ℤ) ^ (g - b) = ((2 ^ (g - b) : ℕ) : ℤ) := by push_cast; rfl
  have h5 : 1 ≤ 2 ^ (g - b) := Nat.one_le_two_pow
  omega

theorem near_half (hb : b ≤ g) (hx : x ∈ half D b g) (hx' : x' ∈ half D b g) :
    near g x (mirror x') ≤ 2 ^ b := by
  have h1 : (2 : ℝ) ^ (g - b) ≤ gap x (mirror x') := by exact_mod_cast (gap_half hx hx').2
  have h2 := mul_le_mul_of_nonneg_left h1 (side_pos g).le
  rw [side_split hb] at h2
  refine (inv_anti₀ (side_pos _) h2).trans_eq ?_
  rw [side, one_div, inv_pow, inv_inv]

theorem room_cube (hx : x ∈ cube D g) (hy : y ∈ room g x) (k : Fin 3) : |y k| ≤ D := by
  have h1 := mem_cube.mp hx k
  have h2 : -((D : ℝ) * 2 ^ g) ≤ x k := by exact_mod_cast h1.1
  have h3 : (x k : ℝ) + 1 ≤ D * 2 ^ g := by exact_mod_cast h1.2
  have h4 := mul_le_mul_of_nonneg_left h2 (side_pos g).le
  have h5 := mul_le_mul_of_nonneg_left h3 (side_pos g).le
  have h6 := scale_mul g D
  have h7 : side g * x k ≤ y k ∧ y k ≤ side g * x k + side g := hy k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem room_norm (hx : x ∈ cube D g) (hy : y ∈ room g x) : ‖y‖ ≤ 3 * D := by
  have h := room_cube hx hy
  exact (Mass.norm_le_sum y).trans (by linarith [h 0, h 1, h 2])

theorem room_half (hb : b ≤ g) (hx : x ∈ half D b g) (hy : y ∈ room g x) : y 0 ≤ -side b := by
  have h1 := (mem_filter.mp hx).2
  have h2 : (x 0 : ℝ) + 1 + 2 ^ (g - b) ≤ 0 := by exact_mod_cast (show x 0 + 1 + 2 ^ (g - b) ≤ 0 by omega)
  have h3 := mul_nonpos_of_nonneg_of_nonpos (side_pos g).le h2
  have h4 : y 0 ≤ side g * x 0 + side g := (hy 0).2
  linarith [side_split hb]

theorem stick_dist (hy : y ∈ stick g a x) (hu : u ∈ stick g a x) : dist y u ≤ 3 * length a := by
  have h1 : width a ≤ length a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (show a ≤ 2 * a by omega)
  have h2 (k : Fin 3) : Mass.sides (width a) (length a) k ≤ length a := by
    fin_cases k
    exacts [h1, h1, le_rfl]
  have h3 (k : Fin 3) : |(y - u) k| ≤ length a := by
    obtain ⟨h4, h5⟩ := hy k
    obtain ⟨h6, h7⟩ := hu k
    rw [PiLp.sub_apply]
    exact abs_le.mpr ⟨by linarith [h2 k], by linarith [h2 k]⟩
  rw [dist_eq_norm]
  exact (Mass.norm_le_sum _).trans (by linarith [h3 0, h3 1, h3 2])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
