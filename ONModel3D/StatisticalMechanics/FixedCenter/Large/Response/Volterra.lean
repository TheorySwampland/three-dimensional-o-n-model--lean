module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

/-! Nonnegativity for a linear integral system with nonnegative kernels.
It replaces the open field chains in uniform-phase-diagram/arm/conditional.md,
lines 25–41, by an integral equation in the squared radii and the field. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory Set

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integral_exp_le {c x : ℝ} (hc : 0 < c) :
    ∫ s in (0:ℝ)..x, Real.exp (c * s) ≤ Real.exp (c * x) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun s => Real.exp s) hc.ne', integral_exp,
    mul_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le)

/-- The box of radii. -/
def box (I : Type*) : Set (I → ℝ) := {r | ∀ i, r i ∈ Icc (0:ℝ) 1}

omit [Fintype I] [DecidableEq I] in
theorem isCompact_box : IsCompact (box I) := by
  have : box I = Set.pi univ fun _ => Icc (0:ℝ) 1 := by
    ext r
    simp only [box, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc

omit [Fintype I] in
theorem update_mem_box {r : I → ℝ} (hr : r ∈ box I) (i : I) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Function.update r i s ∈ box I := by
  intro k
  by_cases h : k = i
  · subst h
    simpa using hs
  · simpa [h] using hr k

theorem sum_update (r : I → ℝ) (i : I) (s : ℝ) :
    ∑ k, Function.update r i s k = s + (∑ k, r k - r i) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.sum_sdiff
    (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)), Finset.sum_singleton]
  ring

variable {f : ℝ → (I → ℝ) → ℝ} {g : I → ℝ → (I → ℝ) → ℝ} {h : I → ℝ} {A : I → I → ℝ}

/-- One step of the exponential bound for the negative parts. -/
private theorem step (hf : Continuous (Function.uncurry f))
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (hh : ∀ i, 0 ≤ h i) (hA : ∀ i j, 0 ≤ A i j)
    (h0 : ∀ r ∈ box I, 0 ≤ f 0 r)
    (ef : ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I, f τ r = f 0 r + ∫ s in (0:ℝ)..τ, ∑ i, h i * g i s r)
    (eg : ∀ i, ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I, g i τ r = ∫ s in (0:ℝ)..r i,
      s * (τ * h i * f τ (Function.update r i s) + ∑ j, A i j * g j τ (Function.update r i s)))
    {c B : ℝ} (hc : c = 2 * (1 + ∑ i, h i + ∑ i, ∑ j, A i j)) (hB : 0 ≤ B)
    (bf : ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I, -(B * Real.exp (c * (τ + ∑ k, r k))) ≤ f τ r)
    (bg : ∀ i, ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I,
      -(B * Real.exp (c * (τ + ∑ k, r k))) ≤ g i τ r) :
    (∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I, -(B/2 * Real.exp (c * (τ + ∑ k, r k))) ≤ f τ r) ∧
      ∀ i, ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I,
        -(B/2 * Real.exp (c * (τ + ∑ k, r k))) ≤ g i τ r := by
  have hs : 0 ≤ ∑ i, h i := Finset.sum_nonneg fun i _ => hh i
  have ha (i) : 0 ≤ ∑ j, A i j := Finset.sum_nonneg fun j _ => hA i j
  have hS : 0 ≤ ∑ i, ∑ j, A i j := Finset.sum_nonneg fun i _ => ha i
  have hc0 : 0 < c := by rw [hc]; positivity
  constructor
  · intro τ hτ r hr
    rw [ef τ hτ r hr]
    let D := Real.exp (c * ∑ k, r k)
    have hb : ∀ s ∈ Icc (0:ℝ) τ, -((∑ i, h i) * B * D * Real.exp (c * s)) ≤ ∑ i, h i * g i s r := by
      intro s hs'
      have : -((∑ i, h i) * B * D * Real.exp (c * s)) =
          ∑ i, h i * -(B * Real.exp (c * (s + ∑ k, r k))) := by
        rw [← Finset.sum_mul, mul_add, Real.exp_add]
        ring
      rw [this]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (bg i s ⟨hs'.1, hs'.2.trans hτ.2⟩ r hr) (hh i)
    have hc1 : Continuous fun s : ℝ => ∑ i, h i * g i s r :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        ((hg i).comp (continuous_id.prodMk continuous_const))
    have hi := intervalIntegral.integral_mono_on (μ := volume) hτ.1
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hc1.intervalIntegrable _ _) hb
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hi
    have he := mul_le_mul_of_nonneg_left (integral_exp_le (x := τ) hc0)
      (by positivity : 0 ≤ (∑ i, h i) * B * D)
    have hk : (∑ i, h i) * B * D * (Real.exp (c * τ) / c) ≤
        B/2 * Real.exp (c * (τ + ∑ k, r k)) := by
      rw [mul_add, Real.exp_add, ← mul_div_assoc, div_le_iff₀ hc0]
      have : (∑ i, h i) ≤ c / 2 := by rw [hc]; linarith
      have hp : 0 ≤ B * D * Real.exp (c * τ) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right this hp]
    linarith [h0 r hr]
  · intro i τ hτ r hr
    rw [eg i τ hτ r hr]
    let D := Real.exp (c * (τ + (∑ k, r k - r i)))
    let H := h i + ∑ j, A i j
    have hH : 0 ≤ H := add_nonneg (hh i) (ha i)
    have hb : ∀ s ∈ Icc (0:ℝ) (r i), -(H * B * D * Real.exp (c * s)) ≤
        s * (τ * h i * f τ (Function.update r i s) + ∑ j, A i j * g j τ (Function.update r i s)) := by
      intro s hs'
      have h1 : s ≤ 1 := hs'.2.trans (hr i).2
      have hu := update_mem_box hr i ⟨hs'.1, h1⟩
      let E := B * Real.exp (c * (τ + ∑ k, Function.update r i s k))
      have hE : 0 ≤ E := by positivity
      have e1 : E = B * D * Real.exp (c * s) := by
        change B * Real.exp _ = B * Real.exp _ * Real.exp _
        rw [mul_assoc, ← Real.exp_add, sum_update]
        ring_nf
      have h2 : -(H * E) ≤ τ * h i * f τ (Function.update r i s) +
          ∑ j, A i j * g j τ (Function.update r i s) := by
        have a1 : -(h i * E) ≤ τ * h i * f τ (Function.update r i s) := by
          have hq := mul_le_mul_of_nonneg_left (bf τ hτ _ hu) (mul_nonneg hτ.1 (hh i))
          have hq' : τ * h i * E ≤ h i * E := by
            have := mul_le_mul_of_nonneg_right hτ.2 (mul_nonneg (hh i) hE)
            linarith
          have hq2 : τ * h i * -E ≤ τ * h i * f τ (Function.update r i s) := hq
          linarith
        have a2 : -((∑ j, A i j) * E) ≤ ∑ j, A i j * g j τ (Function.update r i s) := by
          rw [← mul_neg, Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bg j τ hτ _ hu) (hA i j)
        have : H * E = h i * E + (∑ j, A i j) * E := add_mul _ _ _
        linarith
      have h3 : -(H * E) ≤ s * -(H * E) := by
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hH hE)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h2 hs'.1
      have h5 : H * B * D * Real.exp (c * s) = H * E := by rw [e1]; ring
      rw [h5]
      exact h3.trans h4
    have hu : Continuous fun s : ℝ => (τ, Function.update r i s) :=
      continuous_const.prodMk (continuous_const.update i continuous_id)
    have hc1 : Continuous fun s : ℝ =>
        s * (τ * h i * f τ (Function.update r i s) + ∑ j, A i j * g j τ (Function.update r i s)) :=
      continuous_id.mul ((continuous_const.mul (hf.comp hu)).add
        (continuous_finsetSum _ fun j _ => continuous_const.mul ((hg j).comp hu)))
    have hi := intervalIntegral.integral_mono_on (μ := volume) (hr i).1
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hc1.intervalIntegrable _ _) hb
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hi
    have he := mul_le_mul_of_nonneg_left (integral_exp_le (x := r i) hc0)
      (by positivity : 0 ≤ H * B * D)
    have hk : H * B * D * (Real.exp (c * r i) / c) ≤ B/2 * Real.exp (c * (τ + ∑ k, r k)) := by
      have e2 : Real.exp (c * (τ + ∑ k, r k)) = D * Real.exp (c * r i) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e2, ← mul_div_assoc, div_le_iff₀ hc0]
      have : H ≤ c / 2 := by
        have q1 := Finset.single_le_sum (fun i _ => hh i) (Finset.mem_univ i)
        have q2 := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i)
        rw [hc]
        change h i + ∑ j, A i j ≤ _
        linarith
      have hp : 0 ≤ B * D * Real.exp (c * r i) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right this hp]
    linarith

theorem volterra_nonneg (hf : Continuous (Function.uncurry f))
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (hh : ∀ i, 0 ≤ h i) (hA : ∀ i j, 0 ≤ A i j)
    (h0 : ∀ r ∈ box I, 0 ≤ f 0 r)
    (ef : ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I, f τ r = f 0 r + ∫ s in (0:ℝ)..τ, ∑ i, h i * g i s r)
    (eg : ∀ i, ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I, g i τ r = ∫ s in (0:ℝ)..r i,
      s * (τ * h i * f τ (Function.update r i s) + ∑ j, A i j * g j τ (Function.update r i s)))
    {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) {r : I → ℝ} (hr : r ∈ box I) : 0 ≤ f τ r := by
  let c := 2 * (1 + ∑ i, h i + ∑ i, ∑ j, A i j)
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ ∑ i, h i := Finset.sum_nonneg fun i _ => hh i
    have h2 : 0 ≤ ∑ i, ∑ j, A i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
    positivity
  have hK := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_box (I := I))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hCg (i) := hK.exists_bound_of_continuousOn (hg i).continuousOn
  choose D hD using hCg
  let B := |C| + ∑ i, |D i|
  have hB : 0 ≤ B := by positivity
  have hone {τ : ℝ} {r : I → ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (hr : r ∈ box I) :
      1 ≤ Real.exp (c * (τ + ∑ k, r k)) := Real.one_le_exp
    (mul_nonneg hc0 (add_nonneg hτ.1 (Finset.sum_nonneg fun k _ => (hr k).1)))
  have hall (n : ℕ) :
      (∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I, -(B/2^n * Real.exp (c * (τ + ∑ k, r k))) ≤ f τ r) ∧
        ∀ i, ∀ τ ∈ Icc (0:ℝ) 1, ∀ r ∈ box I,
          -(B/2^n * Real.exp (c * (τ + ∑ k, r k))) ≤ g i τ r := by
    induction n with
    | zero =>
      rw [pow_zero, div_one]
      constructor
      · intro τ hτ r hr
        have h1 := (abs_le.mp (hC (τ, r) ⟨hτ, hr⟩)).1
        have h2 := mul_le_mul_of_nonneg_left (hone hτ hr) hB
        have h3 : C ≤ B := (le_abs_self C).trans (le_add_of_nonneg_right (by positivity))
        change -C ≤ f τ r at h1
        linarith
      · intro i τ hτ r hr
        have h1 := (abs_le.mp (hD i (τ, r) ⟨hτ, hr⟩)).1
        have h2 := mul_le_mul_of_nonneg_left (hone hτ hr) hB
        have h3 : D i ≤ B := (le_abs_self _).trans
          ((Finset.single_le_sum (f := fun i => |D i|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _)))
        change -(D i) ≤ g i τ r at h1
        linarith
    | succ n ih =>
      have := step hf hg hh hA h0 ef eg (c := c) rfl (by positivity) ih.1 ih.2
      simpa only [pow_succ, div_div] using this
  have hl : Filter.Tendsto (fun n : ℕ => -(B/2^n * Real.exp (c * (τ + ∑ k, r k))))
      Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul B
    simpa [div_eq_mul_inv] using (this.mul_const (Real.exp (c * (τ + ∑ k, r k)))).neg
  exact le_of_tendsto hl (Filter.Eventually.of_forall fun n => (hall n).1 τ hτ r hr)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
