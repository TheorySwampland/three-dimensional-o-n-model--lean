module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Cutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The cutoff to a shell. It is one between the radii l / 2 and 3 l and vanishes
outside the radii l / 4 and 4 l, with constants independent of l. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open Real (smoothTransition)

/-- One on a cube and zero outside a larger one. -/
def tent (l : ℕ) (c a : ℝ) (x : Site) : ℝ :=
  ramp l c (-a) 0 x * ramp l c a 0 x * (ramp l c (-a) 1 x * ramp l c a 1 x) *
    (ramp l c (-a) 2 x * ramp l c a 2 x)

theorem exists_tent : ∃ K : ℝ, ∀ (l : ℕ) (c a : ℝ), |a| ≤ 4 → Mild l K (tent l c a) := by
  obtain ⟨K, h⟩ := exists_ramp
  refine ⟨4 * (4 * (4 * K * K) * (4 * K * K)) * (4 * K * K), fun l c a ha => ?_⟩
  have h1 (i : Fin 3) := (h l c (-a) i (by rwa [abs_neg])).mul (h l c a i ha)
  exact ((h1 0).mul (h1 1)).mul (h1 2)

theorem tent_mem (l : ℕ) (c a : ℝ) (x : Site) : tent l c a x ∈ Set.Icc 0 1 := by
  have key {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) : s * t ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  have h (i : Fin 3) := key (ramp_mem l c (-a) i x) (ramp_mem l c a i x)
  exact key (key (h 0) (h 1)) (h 2)

theorem tent_one {l : ℕ} {c a : ℝ} (ha : 0 ≤ a) {x : Site}
    (h : ∀ i, a * |(x i : ℝ)| / l ≤ c - 1) : tent l c a x = 1 := by
  have h1 (i : Fin 3) (b : ℝ) (hb : |b| = a) : ramp l c b i x = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h2 : -(b * x i / l) ≤ a * |(x i : ℝ)| / l := by
      refine (neg_le_abs _).trans (le_of_eq ?_)
      rw [abs_div, abs_mul, hb, Nat.abs_cast]
    linarith [h i]
  have h2 : |(-a)| = a := by rw [abs_neg, abs_of_nonneg ha]
  simp only [tent, h1 _ _ h2, h1 _ _ (abs_of_nonneg ha), mul_one]

theorem tent_zero {l : ℕ} {c a : ℝ} {x : Site} {i : Fin 3}
    (h : c ≤ a * |(x i : ℝ)| / l) : tent l c a x = 0 := by
  have h1 : ramp l c (-a) i x * ramp l c a i x = 0 := by
    rcases le_total 0 (x i : ℝ) with h2 | h2
    · refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
      rw [abs_of_nonneg h2] at h
      rw [neg_mul, neg_div]
      linarith
    · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_)
      rw [abs_of_nonpos h2, mul_neg, neg_div] at h
      linarith
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 <;>
    simp only [tent, h1, zero_mul, mul_zero]

theorem norm_coordinate (x : Site) (i : Fin 3) : |(x i : ℝ)| ≤ ‖x‖ := by
  rw [← Int.norm_eq_abs]
  exact norm_le_pi_norm x i

theorem exists_coordinate (x : Site) : ∃ i, |(x i : ℝ)| = ‖x‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => ‖x i‖₊
  refine ⟨i, ?_⟩
  rw [← Int.norm_eq_abs, ← coe_nnNorm, ← hi]
  rfl

/-- The cutoff to a shell. -/
theorem exists_cutoff : ∃ K : ℝ, ∀ l : ℕ, 1 ≤ l → ∃ φ : Site → ℝ, Mild l K φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∀ x, φ x ≠ 0 → (l:ℝ) / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * l) ∧
      ∀ x, (l:ℝ) / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * l → φ x = 1 := by
  obtain ⟨K, h⟩ := exists_tent
  refine ⟨4 * K * (K + 1), fun l hl => ⟨fun x => tent l 4 1 x * (1 - tent l 2 4 x),
    (h l 4 1 (by norm_num)).mul (h l 2 4 (by norm_num)).one_sub, fun x => ?_, fun x hx => ?_,
    fun x h1 h2 => ?_⟩⟩
  · exact mul_nonneg (tent_mem l 4 1 x).1 (sub_nonneg.mpr (tent_mem l 2 4 x).2)
  · have hl0 : (0:ℝ) < l := by exact_mod_cast hl
    obtain ⟨i, hi⟩ := exists_coordinate x
    constructor
    · by_contra hn
      refine hx ?_
      dsimp only
      rw [tent_one (l := l) (c := 2) (a := 4) (by norm_num) fun j => ?_, sub_self, mul_zero]
      rw [div_le_iff₀ hl0]
      linarith [norm_coordinate x j, not_le.mp hn]
    · by_contra hn
      refine hx ?_
      dsimp only
      rw [tent_zero (l := l) (c := 4) (a := 1) (i := i), zero_mul]
      rw [le_div_iff₀ hl0, hi]
      linarith [not_le.mp hn]
  · have hl0 : (0:ℝ) < l := by exact_mod_cast hl
    obtain ⟨i, hi⟩ := exists_coordinate x
    dsimp only
    rw [tent_one (l := l) (c := 4) (a := 1) (by norm_num) fun j => ?_,
      tent_zero (l := l) (c := 2) (a := 4) (i := i), sub_zero, one_mul]
    · rw [le_div_iff₀ hl0, hi]
      linarith
    · rw [div_le_iff₀ hl0]
      linarith [norm_coordinate x j]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
