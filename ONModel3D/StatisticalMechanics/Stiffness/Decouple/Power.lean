module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Site
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Statement
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The change of every order from the mean change and one higher moment. The
uniform new spin has a bounded density with respect to the conditional one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function

variable {N : ℕ+} {β : ℝ} {x : Site} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Ψ : SpinConfiguration N → ℝ} {B q : ℝ}

theorem abs_sub_rpow_le (a b : ℝ) {m : ℝ} (hm : 1 ≤ m) :
    |a - b| ^ m ≤ 2 ^ m * (|a| ^ m + |b| ^ m) := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : |a - b| ≤ 2 * max |a| |b| :=
    (abs_sub a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  refine (Real.rpow_le_rpow (abs_nonneg _) h1 hm0).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg a))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_cases |a| |b| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

/-- The mean change under the conditional law. -/
def shiftMean (β : ℝ) (x : Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    (Ψ : SpinConfiguration N → ℝ) : ℝ :=
  ∫ p, |Ψ (update p.2 x p.1) - Ψ p.2| ∂renewal β x ν

theorem integrable_renewal {F : Spin N × SpinConfiguration N → ℝ} (hF : Measurable F) {c : ℝ}
    (h : ∀ p, |F p| ≤ c) : Integrable F (renewal β x ν) :=
  Integrable.of_bound hF.aestronglyMeasurable c (Eventually.of_forall h)

theorem measurable_replace (hΨ : Measurable Ψ) (x : Site) :
    Measurable fun p : Spin N × SpinConfiguration N => |Ψ (update p.2 x p.1) - Ψ p.2| := by
  have h := (hΨ.comp (continuous_replace (N := N) x).measurable).sub (hΨ.comp measurable_snd)
  exact continuous_abs.measurable.comp h

theorem abs_change_le (hB : ∀ σ, |Ψ σ| ≤ B) (p : Spin N × SpinConfiguration N) :
    |Ψ (update p.2 x p.1) - Ψ p.2| ≤ 2 * B :=
  (abs_sub _ _).trans (by linarith [hB (update p.2 x p.1), hB p.2])

/-- The change under a uniform spin and under the conditional law. -/
theorem change_le_renewal (β : ℝ) (x : Site) (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B)
    (hq : 0 ≤ q) : change ν q Ψ x ≤ Real.exp (12 * |β|) *
      ∫ p, |Ψ (update p.2 x p.1) - Ψ p.2| ^ q ∂renewal β x ν := by
  let F (p : Spin N × SpinConfiguration N) := |Ψ (update p.2 x p.1) - Ψ p.2| ^ q
  have hF : Measurable F := (measurable_replace hΨ x).pow_const q
  have hb (p) : |F p| ≤ (2 * B) ^ q := by
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_change_le hB p) hq
  have hi : Integrable F ((sphereLaw N).prod ν.toMeasure) :=
    Integrable.of_bound hF.aestronglyMeasurable _ (Eventually.of_forall hb)
  have hj : Integrable (fun p => odds β x p.1 p.2 * F p) ((sphereLaw N).prod ν.toMeasure) :=
    Integrable.of_bound ((continuous_odds β x).measurable.mul hF).aestronglyMeasurable
      (Real.exp (12 * |β|) * (2 * B) ^ q) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (odds_pos β x p.1 p.2)]
        exact mul_le_mul (odds_le β x p.1 p.2) (hb p) (abs_nonneg _) (Real.exp_pos _).le)
  have e1 : change ν q Ψ x = ∫ p, F p ∂(sphereLaw N).prod ν.toMeasure :=
    (integral_prod_symm F hi).symm
  rw [e1, integral_renewal, ← integral_const_mul]
  refine integral_mono hi (hj.const_mul _) fun p => ?_
  have h := mul_le_mul_of_nonneg_right (one_le_odds β x p.1 p.2) (by positivity : 0 ≤ F p)
  rw [one_mul, mul_assoc] at h
  exact h

/-- The change of order q is at most the root of the mean change times the root of
a higher moment. -/
theorem change_le (hg : IsGibbsState β ν) (x : Site) (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B)
    (hq : 1 ≤ q) : change ν q Ψ x ≤ Real.exp (12 * |β|) * (√(shiftMean β x ν Ψ) *
      √(2 ^ (2 * q) * ∫ σ, |Ψ σ| ^ (2 * q - 1) ∂ν.toMeasure)) := by
  let D (p : Spin N × SpinConfiguration N) := |Ψ (update p.2 x p.1) - Ψ p.2|
  let m := 2 * q - 1
  have hm : 1 ≤ m := by simp only [m]; linarith
  have hm0 : 0 ≤ m := by linarith
  have hD : Measurable D := measurable_replace hΨ x
  have hD0 (p) : 0 ≤ D p := abs_nonneg _
  have hDB (p) : D p ≤ 2 * B := abs_change_le hB p
  have hmem {r : ℝ} (hr : 0 ≤ r) : MemLp (fun p => D p ^ r) 2 (renewal β x ν) :=
    MemLp.of_bound (hD.pow_const r).aestronglyMeasurable ((2 * B) ^ r)
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (hD0 p) (hDB p) hr)
  refine (change_le_renewal β x hΨ hB (by linarith)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h1 := Compact.integral_mul_le (hmem (r := 1 / 2) (by norm_num)) (hmem (r := m / 2) (by linarith))
  have e1 (p) : |D p ^ (1 / 2 : ℝ) * D p ^ (m / 2)| = D p ^ q := by
    rw [abs_of_nonneg (by positivity), ← Real.rpow_add_of_nonneg (hD0 p) (by norm_num) (by linarith)]
    congr 1
    simp only [m]
    ring
  have e2 (p) (r : ℝ) (hr : 0 ≤ r) : (D p ^ (r / 2)) ^ 2 = D p ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hD0 p)]
    congr 1
    push_cast
    ring
  simp only [e1, e2 _ m hm0, e2 _ 1 zero_le_one, Real.rpow_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have hP : Measurable fun σ => |Ψ σ| ^ m := (continuous_abs.measurable.comp hΨ).pow_const m
  have hPb (σ) : |(|Ψ σ| ^ m)| ≤ B ^ m := by
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hB σ) hm0
  have i1 : Integrable (fun p : Spin N × SpinConfiguration N => |Ψ (update p.2 x p.1)| ^ m)
      (renewal β x ν) :=
    integrable_renewal (hP.comp (continuous_replace x).measurable) fun p => hPb _
  have i2 : Integrable (fun p : Spin N × SpinConfiguration N => |Ψ p.2| ^ m) (renewal β x ν) :=
    integrable_renewal (hP.comp measurable_snd) fun p => hPb _
  have h2 : ∫ p, D p ^ m ∂renewal β x ν ≤
      ∫ p, 2 ^ m * (|Ψ (update p.2 x p.1)| ^ m + |Ψ p.2| ^ m) ∂renewal β x ν := by
    refine integral_mono (integrable_renewal (hD.pow_const m) (c := (2 * B) ^ m) fun p => ?_)
      ((i1.add i2).const_mul _) fun p => abs_sub_rpow_le _ _ hm
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (hD0 p) (hDB p) hm0
  refine h2.trans_eq ?_
  have h3 : ∫ p, |Ψ (update p.2 x p.1)| ^ m ∂renewal β x ν = ∫ σ, |Ψ σ| ^ m ∂ν.toMeasure :=
    integral_renew hg x hP.aestronglyMeasurable
  have h4 : ∫ p, |Ψ p.2| ^ m ∂renewal β x ν = ∫ σ, |Ψ σ| ^ m ∂ν.toMeasure :=
    integral_keep β x hP.aestronglyMeasurable
  rw [integral_const_mul, integral_add i1 i2, h3, h4]
  have h5 : (2:ℝ) ^ (2 * q) = 2 ^ m * 2 := by
    have h6 : 2 * q = m + 1 := by simp only [m]; ring
    rw [h6, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h5]
  ring

/-- The sum over a finite set of sites. -/
theorem sum_change_le (hg : IsGibbsState β ν) (s : Finset Site) (hΨ : Measurable Ψ)
    (hB : ∀ σ, |Ψ σ| ≤ B) (hq : 1 ≤ q) {C : ℝ}
    (hC : ∫ σ, |Ψ σ| ^ (2 * q - 1) ∂ν.toMeasure ≤ C) :
    ∑ x ∈ s, change ν q Ψ x ≤ Real.exp (12 * |β|) * √(2 ^ (2 * q) * C) *
      (√(s.card) * √(∑ x ∈ s, shiftMean β x ν Ψ)) := by
  have h0 (x : Site) : 0 ≤ shiftMean β x ν Ψ := integral_nonneg fun _ => abs_nonneg _
  have h1 : ∑ x ∈ s, √(shiftMean β x ν Ψ) ≤ √(s.card) * √(∑ x ∈ s, shiftMean β x ν Ψ) := by
    have h := Real.sum_sqrt_mul_sqrt_le s (f := fun _ : Site => (1:ℝ))
      (g := fun x => shiftMean β x ν Ψ) (fun _ => zero_le_one) h0
    simpa using h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (change_le hg x hΨ hB hq).trans ?_
  have h2 : √(2 ^ (2 * q) * ∫ σ, |Ψ σ| ^ (2 * q - 1) ∂ν.toMeasure) ≤ √(2 ^ (2 * q) * C) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC (by positivity))
  calc _ ≤ Real.exp (12 * |β|) * (√(shiftMean β x ν Ψ) * √(2 ^ (2 * q) * C)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
