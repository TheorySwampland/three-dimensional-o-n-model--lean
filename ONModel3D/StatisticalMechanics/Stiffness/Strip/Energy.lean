module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Annulus
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Potential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The energy of the balanced potential on a thick shell under the law of the environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}
  {c d₀ : ℝ}

theorem rise_balanced_le (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ) {g : Site → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (e : LatticeBond) (η : SpinConfiguration N) :
    rise β E (balanced β E n c d₀ L R g) e η ≤
      2 * rise β E (bulk β E R (box (L * R)) g) e η + 2 * rise β E (bulk β E R (box (L * R)) 1) e η := by
  have h1 := lead_mem β E n c d₀ L R η
  have h2 := abs_le.mp (abs_offset_le hβ E n c d₀ L R hg η)
  let a := lead β E n c d₀ L R η
  let b := offset β E n c d₀ L R g η
  let p := bulk β E R (box (L * R)) g (target e) η - bulk β E R (box (L * R)) g e.1 η
  let q := bulk β E R (box (L * R)) 1 (target e) η - bulk β E R (box (L * R)) 1 e.1 η
  have e1 : balanced β E n c d₀ L R g (target e) η - balanced β E n c d₀ L R g e.1 η = a * p - b * q := by
    simp only [balanced, a, b, p, q]
    ring
  rw [rise, e1]
  have ha : a ^ 2 ≤ 1 := pow_le_one₀ h1.1 h1.2
  have hb : b ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_offset_le hβ E n c d₀ L R hg η)
  have h3 : (a * p - b * q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_right ha (sq_nonneg p)
    have h5 := mul_le_mul_of_nonneg_right hb (sq_nonneg q)
    nlinarith [sq_nonneg (a * p + b * q)]
  refine (mul_le_mul_of_nonneg_left h3 (conductance_mem hβ E e η).1).trans_eq ?_
  change _ = 2 * (Compact.conductance β E e η * p ^ 2) + 2 * (Compact.conductance β E e η * q ^ 2)
  ring

theorem integral_rise_env (hβ : 0 ≤ β) (R : ℕ) (P : Finset Site) (g : Site → ℝ) (e : LatticeBond) :
    ∫ η, rise β E (bulk β E R P g) e η ∂(shade E ν).toMeasure =
      ∫ σ, rise β E (bulk β E R P g) e σ ∂ν.toMeasure := by
  refine integral_env ((measurable_conductance hβ E e).mul (((measurable_bulk hβ E R P g _).sub
    (measurable_bulk hβ E R P g _)).pow_const 2)) fun σ => ?_
  rw [rise, rise, bulk_cover, bulk_cover]
  refine congrArg (· * _) ?_
  exact Walk.conductance_cover β E e σ

/-- The energy of the balanced potential on a thick shell. -/
theorem exists_balanced_annulus (h : Shell.Decays β E ν) (hβ : 0 ≤ β) (hn : 1 ≤ n) (c d₀ : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ l : ℝ, 8 ≤ l →
      l ≤ (R:ℝ) ^ (201/100 : ℝ) → ∀ F : Finset LatticeBond,
        (∀ e ∈ F, l * R / 8 ≤ dist e.1 0 ∧ dist e.1 0 ≤ 8 * l * R) →
          (∀ e, Integrable (rise β E (balanced β E n c d₀ L R g) e) (shade E ν).toMeasure) ∧
          ∑ e ∈ F, ∫ η, rise β E (balanced β E n c d₀ L R g) e η ∂(shade E ν).toMeasure ≤
            C * R * l ^ (-(1/100) : ℝ) := by
  obtain ⟨C, hC, h1⟩ := exists_annulus h hβ L
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [h1] with R hR g hg l hl hl' F hF
  have hb (P : Finset Site) (g : Site → ℝ) (e) : Integrable (rise β E (bulk β E R P g) e)
      (shade E ν).toMeasure := by
    refine integrable_rise hβ (fun x => measurable_bulk hβ E R P g x) (B := (∑ y ∈ P, |g y|) / (R:ℝ) ^ 2)
      (fun x η => abs_bulk_le hβ E R P g x η) e
  obtain ⟨B, hB⟩ := exists_balanced_bound hβ E n c d₀ L R g
  have hi (e) : Integrable (rise β E (balanced β E n c d₀ L R g) e) (shade E ν).toMeasure :=
    integrable_rise hβ (fun x => measurable_balanced hβ E hn c d₀ L R g x) hB e
  refine ⟨hi, ?_⟩
  have h2 := hR _ g (source_box hg R) l hl hl' F hF
  have h3 := hR _ 1 (source_one R) l hl hl' F hF
  have h4 (e : LatticeBond) : ∫ η, rise β E (balanced β E n c d₀ L R g) e η ∂(shade E ν).toMeasure ≤
      2 * ∫ σ, rise β E (bulk β E R (box (L * R)) g) e σ ∂ν.toMeasure +
        2 * ∫ σ, rise β E (bulk β E R (box (L * R)) 1) e σ ∂ν.toMeasure := by
    rw [← integral_rise_env (E := E) (ν := ν) hβ R _ g e, ← integral_rise_env (E := E) (ν := ν) hβ R _ 1 e, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hb _ _ e).const_mul 2) ((hb _ _ e).const_mul 2)]
    exact integral_mono (hi e) (((hb _ _ e).const_mul 2).add ((hb _ _ e).const_mul 2))
      fun η => rise_balanced_le hβ E n c d₀ L R hg e η
  refine (Finset.sum_le_sum fun e _ => h4 e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
