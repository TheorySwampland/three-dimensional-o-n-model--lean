module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cumulant

/-! The means of the Appell tables and the cumulants in a state with a density of nearly full mass,
slow/start.md (3) and the section on the screening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset MeasureTheory
open Table.Partition Table.Partition.Series
open Tensor (joint appell)

variable {Ω V J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- A density of positive mass. -/
structure Density (μ : Measure Ω) (g : Ω → ℝ) : Prop where
  measurable : Measurable g
  range : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1
  mass : 1/2 ≤ ∫ ω, g ω ∂μ

omit [IsProbabilityMeasure μ] in
theorem Density.tame {g : Ω → ℝ} (h : Density μ g) : Tame g :=
  ⟨h.measurable, 1, fun ω => abs_le.2 ⟨by linarith [(h.range ω).1], (h.range ω).2⟩⟩

theorem state_eq (μ : Measure Ω) [IsProbabilityMeasure μ] : state μ = tilted μ fun _ => 1 := by
  funext F; simp [state, tilted]

theorem density_one : Density μ fun _ => (1:ℝ) :=
  ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simp; norm_num⟩

omit [IsProbabilityMeasure μ] in
theorem Density.one {g : Ω → ℝ} (h : Density μ g) : tilted μ g (fun _ => 1) = 1 := by
  have := h.mass
  simp only [tilted, mul_one]
  exact div_self (by linarith)

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem Density.linear {g : Ω → ℝ} (h : Density μ g) {Q : V → Ω → ℝ} (hQ : ∀ v, Tame (Q v)) :
    LinearOn (tilted μ g) Q := by
  choose B hB using fun v => (hQ v).2
  exact linearOn_integral h.tame.integrable (fun v => (hQ v).1.aestronglyMeasurable)
    (B := ∑ v, |B v|) (fun v ω => (hB v ω).trans ((le_abs_self _).trans
      (single_le_sum (f := fun v => |B v|) (fun _ _ => abs_nonneg _) (mem_univ v)))) _

/-- The mean of a finite combination. -/
theorem Density.sum {g : Ω → ℝ} (h : Density μ g) {S : Type} (s : Finset S) (c : S → ℝ)
    {F : S → Ω → ℝ} (hF : ∀ k, Tame (F k)) :
    tilted μ g (fun ω => ∑ k ∈ s, c k * F k ω) = ∑ k ∈ s, c k * tilted μ g (F k) := by
  simp only [tilted, mul_sum]
  rw [integral_finsetSum _ fun k _ => (h.tame.mul ((Tame.const (c k)).mul (hF k))).integrable, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (.of_forall fun ω => by ring)

theorem cauchy {f h : Ω → ℝ} (hf : Tame f) (hh : Tame h) :
    (∫ ω, f ω * h ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, h ω ^ 2 ∂μ := by
  have q (x y : ℝ) : 0 ≤ x ^ 2 * (∫ ω, f ω ^ 2 ∂μ) + 2 * x * y * (∫ ω, f ω * h ω ∂μ) +
      y ^ 2 * ∫ ω, h ω ^ 2 ∂μ := by
    have h1 : ∫ ω, (x * f ω + y * h ω) ^ 2 ∂μ = x ^ 2 * (∫ ω, f ω ^ 2 ∂μ) +
        2 * x * y * (∫ ω, f ω * h ω ∂μ) + y ^ 2 * ∫ ω, h ω ^ 2 ∂μ := by
      have i1 := (hf.pow 2).integrable (μ := μ) |>.const_mul (x ^ 2)
      have i2 := (hf.mul hh).integrable (μ := μ) |>.const_mul (2 * x * y)
      have i3 := (hh.pow 2).integrable (μ := μ) |>.const_mul (y ^ 2)
      calc _ = ∫ ω, ((x ^ 2 * f ω ^ 2 + 2 * x * y * (f ω * h ω)) + y ^ 2 * h ω ^ 2) ∂μ :=
            integral_congr_ae (.of_forall fun ω => by ring)
        _ = (∫ ω, (x ^ 2 * f ω ^ 2 + 2 * x * y * (f ω * h ω)) ∂μ) + ∫ ω, y ^ 2 * h ω ^ 2 ∂μ :=
            integral_add (i1.add i2) i3
        _ = _ := by
            rw [integral_const_mul, ← integral_const_mul (x ^ 2), ← integral_const_mul (2 * x * y)]
            exact congrArg (· + _) (integral_add i1 i2)
    rw [← h1]; exact integral_nonneg fun ω => sq_nonneg _
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hC : 0 ≤ ∫ ω, h ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  generalize ∫ ω, f ω ^ 2 ∂μ = A at *
  generalize ∫ ω, h ω ^ 2 ∂μ = C at *
  generalize ∫ ω, f ω * h ω ∂μ = B at *
  by_contra hn
  push Not at hn
  have h1 := q (-B) A
  have h2 := q C (-B)
  have h3 := q 1 (-B)
  have hA0 : A = 0 := by
    by_contra h0
    have : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
    nlinarith
  have hC0 : C = 0 := by
    by_contra h0
    have : 0 < C := lt_of_le_of_ne hC (Ne.symm h0)
    nlinarith
  rw [hA0, hC0] at h3 hn
  nlinarith

/-- The loss of mass bounds the mean of a function without a mean. -/
theorem tilted_le {g : Ω → ℝ} (h : Density μ g) {Φ : Ω → ℝ} (hΦ : Tame Φ)
    (h0 : ∫ ω, Φ ω ∂μ = 0) :
    |tilted μ g Φ| ≤ 2 * √(1 - ∫ ω, g ω ∂μ) * √(∫ ω, Φ ω ^ 2 ∂μ) := by
  have hg := h.tame
  have hπ := h.mass
  have hk : Tame fun ω => 1 - g ω := (Tame.const 1).sub hg
  have e : ∫ ω, g ω * Φ ω ∂μ = -∫ ω, (1 - g ω) * Φ ω ∂μ := by
    have h1 : ∫ ω, (1 - g ω) * Φ ω ∂μ = (∫ ω, Φ ω ∂μ) - ∫ ω, g ω * Φ ω ∂μ := by
      rw [← integral_sub hΦ.integrable (hg.mul hΦ).integrable]
      exact integral_congr_ae (.of_forall fun ω => by ring)
    rw [h1, h0]; ring
  have hs : ∫ ω, (1 - g ω) ^ 2 ∂μ ≤ 1 - ∫ ω, g ω ∂μ := by
    have h1 : 1 - ∫ ω, g ω ∂μ = ∫ ω, (1 - g ω) ∂μ := by
      rw [integral_sub (integrable_const 1) hg.integrable]; simp
    rw [h1]
    refine integral_mono (hk.pow 2).integrable hk.integrable fun ω => ?_
    have := h.range ω
    beta_reduce; nlinarith
  have hc : |∫ ω, (1 - g ω) * Φ ω ∂μ| ≤ √(1 - ∫ ω, g ω ∂μ) * √(∫ ω, Φ ω ^ 2 ∂μ) := by
    have h2 : (∫ ω, (1 - g ω) * Φ ω ∂μ) ^ 2 ≤ (∫ ω, (1 - g ω) ^ 2 ∂μ) * ∫ ω, Φ ω ^ 2 ∂μ := cauchy hk hΦ
    rw [← Real.sqrt_mul ((integral_nonneg fun ω => sq_nonneg _).trans hs)]
    refine Real.abs_le_sqrt (h2.trans (mul_le_mul_of_nonneg_right hs
      (integral_nonneg fun ω => sq_nonneg _)))
  rw [tilted, e, neg_div, abs_neg, abs_div, abs_of_pos (by linarith : 0 < ∫ ω, g ω ∂μ),
    div_le_iff₀ (by linarith)]
  refine hc.trans ?_
  have := mul_nonneg (Real.sqrt_nonneg (1 - ∫ ω, g ω ∂μ)) (Real.sqrt_nonneg (∫ ω, Φ ω ^ 2 ∂μ))
  nlinarith

omit [Fintype V] [DecidableEq V] in
theorem removed_tame {Q : V → Ω → ℝ} (hQ : ∀ v, Tame (Q v)) (p : ℕ → Prop) [DecidablePred p]
    (E : (Ω → ℝ) → ℝ) (x : J → V) : Tame (removed p E Q x) := by
  unfold removed wick
  exact Tame.sum _ fun S _ => (Tame.prod _ fun i _ => hQ (x i)).mul (.const _)

/-- The means of the Appell tables of the state without a report, in the state with a density. -/
theorem appell_mean {g : Ω → ℝ} (hg : Density μ g) {Q : V → Ω → ℝ} (hQ : ∀ v, Tame (Q v))
    {χ : V → ℝ} {t θ : ℝ} {m k : ℕ} (h : Small (state μ) Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (mark : J → Bool) [Nonempty J] (hm : 2 * Fintype.card J ≤ m) (hk : 2 * marks mark ≤ k) :
    size (act (slots χ mark) fun x => tilted μ g (removed (fun _ => True) (state μ) Q x)) ≤
      2 * √(1 - ∫ ω, g ω ∂μ) * ((2 * Fintype.card J : ℝ) ^ Fintype.card J * ∏ i, fac t θ mark i) := by
  have h1 : Density μ fun _ => (1:ℝ) := density_one
  have hl : LinearOn (state μ) Q := by rw [state_eq]; exact h1.linear hQ
  have hs1 : state μ (fun _ => 1) = 1 := by rw [state_eq]; exact h1.one
  let A := removed (J := J) (fun _ => True) (state μ) Q
  have hA (x : J → V) : Tame (A x) := removed_tame hQ _ _ x
  let w (x : J → V) : ℝ := ∏ i, if mark i then χ (x i) else 1
  set v := act (slots χ mark) fun x => tilted μ g (A x) with hv
  have ev (x) : v x = w x * tilted μ g (A x) := act_diag _ _ x
  let Φ (ω : Ω) : ℝ := ∑ x, v x * w x * A x ω
  have hΦ : Tame Φ := Tame.sum _ fun x _ => (Tame.const _).mul (hA x)
  have e1 : tilted μ g Φ = size v ^ 2 := by
    rw [hg.sum univ (fun x => v x * w x) hA, size_sq]
    exact sum_congr rfl fun x _ => by rw [mul_assoc, ← ev]; ring
  have e0 : ∫ ω, Φ ω ∂μ = 0 := by
    have h2 := h1.sum univ (fun x => v x * w x) hA
    rw [← state_eq] at h2
    refine h2.trans (sum_eq_zero fun x _ => ?_)
    have : state μ (A x) = 0 := by
      have := mean_appell (hl J x) hs1
      rwa [appell_eq] at this
    rw [this, mul_zero]
  set G := (2 * Fintype.card J : ℝ) ^ (2 * Fintype.card J) * (∏ i, fac t θ mark i) ^ 2 with hG
  have e2 : ∫ ω, Φ ω ^ 2 ∂μ ≤ G * size v ^ 2 := by
    have h2 := (h.appell_gram ht hθ hl hs1 mark hm hk).equiv leftPart rightPart
    have h3 := (le_abs_self _).trans (h2.2 v v)
    refine (le_of_eq ?_).trans (h3.trans (le_of_eq (by rw [sq]; ring)))
    have h4 (ω) : Φ ω ^ 2 = ∑ p : (J → V) × (J → V), (v p.1 * w p.1 * (v p.2 * w p.2)) *
        (A p.1 ω * A p.2 ω) := by
      rw [sq, sum_mul_sum, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    have h5 := h1.sum univ (fun p : (J → V) × (J → V) => v p.1 * w p.1 * (v p.2 * w p.2))
      fun p => (hA p.1).mul (hA p.2)
    rw [← state_eq] at h5
    simp only [h4]
    refine h5.trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [bend_elim, show slots χ (Sum.elim mark mark) = fun i => diag fun v =>
      if Sum.elim mark mark i then χ v else 1 from rfl, act_diag, Fintype.prod_sum_type]
    change _ = w x * w y * state μ (fun ω => A x ω * A y ω) * v x * v y
    ring
  have h6 := tilted_le hg hΦ e0
  rw [e1, abs_of_nonneg (sq_nonneg _)] at h6
  have h7 : √(∫ ω, Φ ω ^ 2 ∂μ) ≤ ((2 * Fintype.card J : ℝ) ^ Fintype.card J *
      ∏ i, fac t θ mark i) * size v := by
    have hp : 0 ≤ ∏ i, fac t θ mark i := prod_nonneg fun i _ => fac_nonneg ht hθ mark i
    have hsv := size_nonneg v
    refine Real.sqrt_le_iff.2 ⟨by positivity, e2.trans (le_of_eq ?_)⟩
    rw [hG]; ring
  have h8 : size v * size v ≤ (2 * √(1 - ∫ ω, g ω ∂μ) * ((2 * Fintype.card J : ℝ) ^ Fintype.card J *
      ∏ i, fac t θ mark i)) * size v := by
    rw [← sq]
    refine h6.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq (by ring)))
  rcases (size_nonneg v).eq_or_lt with h9 | h9
  · rw [← h9]
    have hp : 0 ≤ ∏ i, fac t θ mark i := prod_nonneg fun i _ => fac_nonneg ht hθ mark i
    positivity
  · exact le_of_mul_le_mul_right h8 h9

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
