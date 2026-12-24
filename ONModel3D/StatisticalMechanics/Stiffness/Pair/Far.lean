module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Act
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Family
import Mathlib.Tactic.Linarith

/-! The band near the faces of the box is covered by dyadic rings of six slabs, and
the mean squares of the balanced potential in these rings form a geometric series,
continuity/stiffness.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Cut (extent inset band rim)
open Strip (ring)
open scoped Topology

/-- The six slabs which contain the band, by the axis and the height. -/
def face (M : ℕ) : Fin 6 → Fin 3 × ℝ := ![(0, 0), (0, M), (1, M), (1, -M), (2, M), (2, -M)]

theorem exists_face {M n : ℕ} {x : Site} (hx : x ∈ band M n) :
    ∃ f : Fin 6, |(x (face M f).1 : ℝ) - (face M f).2| ≤ n := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨a, b, c, d⟩ := Cut.rim_le_iff.mp h1
  have h3 : x 0 ≤ n ∨ (M:ℤ) - x 0 ≤ n ∨ (M:ℤ) - |x 1| ≤ n ∨ (M:ℤ) - |x 2| ≤ n := by
    by_contra hn
    push Not at hn
    exact absurd h2 (not_le.mpr (Int.lt_iff_add_one_le.mpr (Cut.rim_le_iff.mpr
      ⟨by omega, by omega, by omega, by omega⟩)))
  have hr {s t : ℤ} (h : |s - t| ≤ n) : |(s:ℝ) - (t:ℝ)| ≤ n := by exact_mod_cast h
  have hs (i : Fin 3) (h0 : 0 ≤ (M:ℤ) - |x i|) (h : (M:ℤ) - |x i| ≤ n) :
      |(x i : ℝ) - M| ≤ n ∨ |(x i : ℝ) - (-M)| ≤ n := by
    rcases abs_cases (x i) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] at h h0
    · exact .inl (by simpa using hr (s := x i) (t := M) (abs_le.mpr ⟨by omega, by omega⟩))
    · exact .inr (by simpa using hr (s := x i) (t := -M) (abs_le.mpr ⟨by omega, by omega⟩))
  rcases h3 with h | h | h | h
  · exact ⟨0, by simpa [face] using hr (s := x 0) (t := 0) (abs_le.mpr ⟨by omega, by omega⟩)⟩
  · exact ⟨1, by simpa [face] using hr (s := x 0) (t := M) (abs_le.mpr ⟨by omega, by omega⟩)⟩
  · rcases hs 1 c h with h' | h'
    · exact ⟨2, by simpa [face] using h'⟩
    · exact ⟨3, by simpa [face] using h'⟩
  · rcases hs 2 d h with h' | h'
    · exact ⟨4, by simpa [face] using h'⟩
    · exact ⟨5, by simpa [face] using h'⟩

/-- The rings which are used at the scale R start at a multiple of the scale. -/
theorem exists_ring {M n R : ℕ} (hR : 1 ≤ R) {r ε : ℝ} (hr : 0 < r) (hn : (n:ℝ) ≤ ε * R) {x : Site}
    (hx : x ∈ band M n) (hd : r * R ≤ dist x 0) :
    ∃ (f : Fin 6) (j : ℕ), r * 2 ^ j * R ≤ M ∧ x ∈ ring (r * 2 ^ j) ε R (face M f).1 (face M f).2 := by
  classical
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hrR : 0 < r * R := by positivity
  obtain ⟨f, hf⟩ := exists_face hx
  obtain ⟨j, h1, h2⟩ := exists_nat_pow_near (show (1:ℝ) ≤ dist x 0 / (r * R) from
    (one_le_div hrR).mpr hd) one_lt_two
  rw [le_div_iff₀ hrR] at h1
  rw [div_lt_iff₀ hrR] at h2
  have h3 : r * 2 ^ j * R ≤ dist x 0 := le_trans (le_of_eq (by ring)) h1
  have h4 : dist x 0 < 2 * (r * 2 ^ j) * R := lt_of_lt_of_eq h2 (by ring)
  have hc (i : Fin 3) : (|x i| : ℝ) ≤ dist x 0 := by
    have := dist_le_pi_dist x 0 i
    rwa [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero] at this
  have h5 : dist x 0 ≤ M := (dist_pi_le_iff (Nat.cast_nonneg M)).mpr fun i => by
    have := Cut.mem_box.mp (Cut.mem_box_of_rim hx.1) i
    rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero]
    exact_mod_cast this
  refine ⟨f, j, h3.trans h5, Finset.mem_filter.mpr ⟨Cut.mem_box.mpr fun i => ?_, h3, hf.trans hn⟩⟩
  have h6 : ((|x i|).toNat : ℝ) ≤ 2 * (r * 2 ^ j) * R := by
    have h7 : ((|x i|).toNat : ℤ) = |x i| := Int.toNat_of_nonneg (abs_nonneg _)
    have h8 : ((|x i|).toNat : ℝ) = |(x i : ℝ)| := by exact_mod_cast h7
    rw [h8]
    exact (hc i).trans h4.le
  have h9 := Nat.le_floor h6
  omega

/-- A sum over a covered set is at most the sum over the cover. -/
theorem sum_cover_le {ι : Type*} (Z : Finset Site) (P : Finset ι) (B : ι → Finset Site) {a : Site → ℝ}
    (ha : ∀ x, 0 ≤ a x) (h : ∀ x ∈ Z, ∃ p ∈ P, x ∈ B p) : ∑ x ∈ Z, a x ≤ ∑ p ∈ P, ∑ x ∈ B p, a x := by
  classical
  calc _ ≤ ∑ x ∈ Z, ∑ p ∈ P, if x ∈ B p then a x else 0 := Finset.sum_le_sum fun x hx => by
        obtain ⟨p, hp, hxp⟩ := h x hx
        refine le_trans (le_of_eq (by rw [ite_eq_left hxp])) (Finset.single_le_sum
          (f := fun p => if x ∈ B p then a x else 0) (fun q _ => ?_) hp)
        split_ifs
        exacts [ha x, le_rfl]
    _ = ∑ p ∈ P, ∑ x ∈ Z, if x ∈ B p then a x else 0 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun p _ => by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
          fun x _ _ => ha x

/-- The rings reach the size of the box at all large scales. -/
theorem eventually_extent : ∀ᶠ R : ℕ in atTop, ∀ l : ℝ, l * R ≤ extent R →
    l ≤ (R:ℝ) ^ (201/100 : ℝ) := by
  have h1 : ∀ᶠ R : ℕ in atTop, (2:ℝ) ≤ (R:ℝ) ^ (7/1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/1000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [h1, eventually_ge_atTop 1] with R h2 hR l hl
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := zero_lt_one.trans_le hR1
  have h3 : (extent R : ℝ) ≤ 2 * (R:ℝ) ^ (3.003 : ℝ) := by
    have h4 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (R:ℝ) ^ (3.003 : ℝ))).le
    have h5 := Real.one_le_rpow hR1 (by norm_num : (0:ℝ) ≤ 3.003)
    rw [extent]
    linarith
  refine le_of_mul_le_mul_right (hl.trans (h3.trans ?_)) hR0
  calc 2 * (R:ℝ) ^ (3.003 : ℝ) ≤ (R:ℝ) ^ (7/1000 : ℝ) * (R:ℝ) ^ (3.003 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (R:ℝ) ^ (201/100 : ℝ) * R := by
        nth_rw 4 [← Real.rpow_one (R:ℝ)]
        rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
        norm_num

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
