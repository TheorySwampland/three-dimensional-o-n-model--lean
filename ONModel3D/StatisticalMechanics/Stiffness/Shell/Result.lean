module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The energy of the marked potential on shells far outside its source, and the
averages, replacements and mean squares on large boxes,
continuity/variable.md section 2, for any number of components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color (IsAligned)
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments Energy conductance)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem norm_target (e : LatticeBond) : |‖target e‖ - ‖e.1‖| ≤ 1 := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← dist_eq_norm]
  exact Walk.dist_adjacent (target_adjacent e).1

/-- The energy on a shell for a nonnegative source. -/
theorem exists_decay_even (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hm : Moments β E ν)
    (he : Energy β E ν) (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) (L₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → (∀ x, 0 ≤ g x) →
      ∀ L : ℝ, 1 ≤ L → L ≤ (R:ℝ) ^ (21/10 : ℝ) → ∀ F : Finset LatticeBond,
        (∀ e ∈ F, ∃ x, (x = e.1 ∨ x = target e) ∧ L * R ≤ dist x 0 ∧ dist x 0 ≤ 2 * L * R) →
          ∑ e ∈ F, ∫ σ, conductance β E e σ *
            (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 ∂ν.toMeasure ≤
              C * R * L ^ (-(1/100) : ℝ) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_ring_even hβ hν ha hm he hs hr L₀
  obtain ⟨C₂, h2⟩ := he L₀
  let M : ℝ := 8 * (L₀ + 1)
  refine ⟨C₁ + |C₂| * M, by positivity, fun R hR Q g hg h0 L hL hL' F hF => ?_⟩
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := zero_lt_one.trans_le hR1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLp : 0 < L ^ (-(1/100) : ℝ) := Real.rpow_pos_of_pos hL0 _
  let l := ⌈L * R⌉₊
  have hl1 : L * R ≤ l := Nat.le_ceil _
  have hl2 : (l:ℝ) < L * R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hLR : (1:ℝ) ≤ L * R := one_le_mul_of_one_le_of_one_le hL hR1
  by_cases hl : 8 * (L₀ + 1) * R ≤ l
  · have hl0 : (0:ℝ) < l := by linarith
    have h8 : (8:ℝ) ≤ l := by
      have a1 : 8 * 1 * 1 ≤ 8 * (L₀ + 1) * R :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.le_add_left 1 L₀)) hR
      exact_mod_cast (by omega : 8 ≤ l)
    have h3 : (l:ℝ) ≤ 2 * (R:ℝ) ^ (31/10 : ℝ) := by
      have a1 : L * R ≤ (R:ℝ) ^ (31/10 : ℝ) := by
        refine (mul_le_mul_of_nonneg_right hL' hR0.le).trans (le_of_eq ?_)
        nth_rw 2 [← Real.rpow_one (R:ℝ)]
        rw [← Real.rpow_add hR0]
        norm_num
      linarith
    refine (h1 R hR Q g hg h0 l hl h3 F fun e he' x hx => ?_).trans ?_
    · obtain ⟨y, hy, h4, h5⟩ := hF e he'
      rw [dist_zero_right] at h4 h5
      have h6 := abs_le.mp (norm_target e)
      have h7 : ‖y‖ - 1 ≤ ‖x‖ ∧ ‖x‖ ≤ ‖y‖ + 1 := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          constructor <;> linarith [h6.1, h6.2]
      constructor <;> linarith [h7.1, h7.2]
    · have h4 : ((R:ℝ) / l) ^ (1/100 : ℝ) ≤ L ^ (-(1/100) : ℝ) := by
        rw [Real.rpow_neg hL0.le, ← Real.inv_rpow hL0.le]
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        rw [inv_eq_one_div, div_le_div_iff₀ hl0 hL0]
        linarith
      calc C₁ * (R * ((R:ℝ) / l) ^ (1/100 : ℝ)) ≤ C₁ * (R * L ^ (-(1/100) : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR0.le) hLp.le
          exact le_add_of_nonneg_right (by positivity)
  · have h3 : L ≤ M := by
      have a1 : (l:ℝ) < 8 * ((L₀:ℝ) + 1) * R := by exact_mod_cast not_le.mp hl
      exact le_of_mul_le_mul_right (hl1.trans a1.le) hR0
    have h4 : 1 ≤ M * L ^ (-(1/100) : ℝ) := by
      have hM : 1 ≤ M := hL.trans h3
      calc (1:ℝ) = L ^ (1/100 : ℝ) * L ^ (-(1/100) : ℝ) := by
            rw [← Real.rpow_add hL0]
            norm_num
        _ ≤ M * L ^ (-(1/100) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hLp.le
            calc L ^ (1/100 : ℝ) ≤ L ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
              _ ≤ M := by rwa [Real.rpow_one]
    calc _ ≤ C₂ * R := h2 R hR Q g hg F
      _ ≤ |C₂| * R * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hR0.le
      _ ≤ |C₂| * R * (M * L ^ (-(1/100) : ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = |C₂| * M * R * L ^ (-(1/100) : ℝ) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR0.le) hLp.le
          exact le_add_of_nonneg_left hC₁

/-- continuity/variable.md (2). -/
theorem decays (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hm : Moments β E ν)
    (he : Energy β E ν) (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) :
    Decays β E ν := by
  intro L₀
  obtain ⟨C, hC, h⟩ := exists_decay_even hβ hν ha hm he hs hr L₀
  refine ⟨4 * C, fun R hR Q g hg L hL hL' F hF => ?_⟩
  obtain ⟨h1, h2⟩ := source_part hg
  have h0 (f : Site → ℝ) (x : Site) : 0 ≤ max (f x) 0 := le_max_right _ _
  have hR0 : (R:ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have fine {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (e : LatticeBond) :
      Integrable (fun σ => conductance β E e σ *
        (bulk β E R Q f (target e) σ - bulk β E R Q f e.1 σ) ^ 2) ν.toMeasure := by
    have hp := fine_pot hβ.le hf R E Q
    exact ((fine_of_mem (Compact.measurable_conductance hβ.le e)
      (fun σ => (Compact.conductance_mem hβ.le e σ).1)
        fun σ => (Compact.conductance_mem hβ.le e σ).2).mul ((hp _).sub (hp _)).sq).integrable
  let p (y : Site) : ℝ := max (g y) 0
  let q (y : Site) : ℝ := max (-g y) 0
  have hsplit (x : Site) (σ : SpinConfiguration N) :
      bulk β E R Q g x σ = bulk β E R Q p x σ - bulk β E R Q q x σ := by
    have h3 := Strip.bulk_combine β E R Q p q 1 (-1) x σ
    have h4 : (fun y => 1 * p y + -1 * q y) = g := by
      funext y
      simp only [p, q]
      rcases le_total (g y) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
    rw [h4] at h3
    rw [h3]
    ring
  have h3 (e : LatticeBond) : ∫ σ, conductance β E e σ *
      (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 ∂ν.toMeasure ≤
        2 * (∫ σ, conductance β E e σ *
          (bulk β E R Q p (target e) σ - bulk β E R Q p e.1 σ) ^ 2 ∂ν.toMeasure +
            ∫ σ, conductance β E e σ *
              (bulk β E R Q q (target e) σ - bulk β E R Q q e.1 σ) ^ 2 ∂ν.toMeasure) := by
    rw [← integral_add (fine (h0 g) e) (fine (h0 fun y => -g y) e), ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun σ =>
      mul_nonneg (Compact.conductance_mem hβ.le e σ).1 (sq_nonneg _))
        (((fine (h0 g) e).add (fine (h0 fun y => -g y) e)).const_mul 2) (.of_forall fun σ => ?_)
    have hc : 0 ≤ conductance β E e σ := (Compact.conductance_mem hβ.le e σ).1
    simp only [hsplit]
    have h4 : (bulk β E R Q p (target e) σ - bulk β E R Q q (target e) σ -
        (bulk β E R Q p e.1 σ - bulk β E R Q q e.1 σ)) ^ 2 ≤
          2 * ((bulk β E R Q p (target e) σ - bulk β E R Q p e.1 σ) ^ 2 +
            (bulk β E R Q q (target e) σ - bulk β E R Q q e.1 σ) ^ 2) := by
      nlinarith [sq_nonneg ((bulk β E R Q p (target e) σ - bulk β E R Q p e.1 σ) +
        (bulk β E R Q q (target e) σ - bulk β E R Q q e.1 σ))]
    calc _ ≤ conductance β E e σ * _ := mul_le_mul_of_nonneg_left h4 hc
      _ = _ := by ring
  refine (Finset.sum_le_sum fun e _ => h3 e).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h4 := h R hR Q p h1 (h0 g) L hL hL' F hF
  have h5 := h R hR Q q h2 (h0 fun y => -g y) L hL hL' F hF
  linarith

/-- The results of variable.md section 2 from the moments and the energy of the
marked potential. -/
theorem hasShells_of_bounds (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hm : Moments β E ν)
    (he : Energy β E ν) (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) :
    HasShells β E ν n t :=
  ⟨smallAverages hβ.le hm, smallSquares hβ hm he hs hr, smallReplacements hβ hm he hs hr,
    decays hβ hν ha hm he hs hr⟩

/-- The results of variable.md section 2 for an aligned phase. -/
theorem hasShells (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) : HasShells β E ν n t :=
  have h := Walk.hasPotentialBounds hβ hν ha hr
  hasShells_of_bounds hβ hν ha h.moments h.energy hs hr

/-- One scale and one threshold for which all results hold. -/
theorem exists_shells (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ (n : ℕ) (t : ℝ), 4 ≤ n ∧ Span.HasSpan β E ν n ∧ Retain.HasRetainedSet β E ν t ∧
      HasShells β E ν n t := by
  obtain ⟨n, hn, hs⟩ := Span.exists_span hβ hν ha
  obtain ⟨t, ht, hr⟩ := Retain.exists_retained hβ hν ha
  exact ⟨n, t, hn, hs, hr t ht le_rfl, hasShells hβ hν ha hs (hr t ht le_rfl)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
