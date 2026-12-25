module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Variance
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantResult
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Positive
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement

/-! The bound of the variance of the total square of an outer coordinate by the
costs of one sweep through the pendants, moderate.md, section 四. The constant is
absolute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b c : Fin N}

/-- The variance as the mean of a square. -/
theorem covariance_eq_mean {I : Type} [Fintype I] {H F : (I → Spin N) → ℝ} (hH : Continuous H)
    (hF : Continuous F) : covariance H F F = mean H fun σ => (F σ - mean H F) ^ 2 := by
  have := Record.law_probability (N := N) hH
  have h1 : Integrable (fun σ => F σ * F σ) (Record.law H) :=
    Record.integrable_continuous (hF.mul hF)
  have h2 : Integrable (fun σ => 2 * mean H F * F σ) (Record.law H) :=
    Record.integrable_continuous (continuous_const.mul hF)
  have h5 : Integrable (fun σ => F σ * F σ - 2 * mean H F * F σ) (Record.law H) := h1.sub h2
  have h3 : ∫ σ, F σ ∂Record.law H = mean H F := (Record.mean_eq_integral H F).symm
  rw [covariance, Record.mean_eq_integral H fun σ => (F σ - mean H F) ^ 2,
    Record.mean_eq_integral H fun σ => F σ * F σ]
  have h4 (σ : I → Spin N) : (F σ - mean H F) ^ 2 =
      F σ * F σ - 2 * mean H F * F σ + mean H F ^ 2 := by ring
  simp only [h4]
  rw [integral_add h5 (integrable_const _), integral_sub h1 h2, integral_const_mul, h3]
  simp
  ring

/-- A list of the outer coordinates which begins with `c`. -/
theorem exists_axes (hc : c ≠ a ∧ c ≠ b) : ∃ (m : ℕ) (f : Fin (m + 1) → Residual a b),
    Function.Bijective f ∧ f 0 = ⟨c, hc⟩ := by
  have : Nonempty (Residual a b) := ⟨⟨c, hc⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Residual a b))
  let f := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨m, f.trans (Equiv.swap (f 0) ⟨c, hc⟩), Equiv.bijective _, Equiv.swap_apply_left _ _⟩

section Total

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (hab : a ≠ b) {β : ℝ}
  (p : Site →+ T) {s h : ℝ} (e : Fin (Fintype.card T) ≃ T) {m : ℕ}
  (axes : Fin (m + 1) → Residual a b) {q l : ℝ}

omit [AddCommGroup T] in
theorem measurable_cost {X : Type} [MeasurableSpace X] {x d : X → ℝ} (hx : Measurable x)
    (hd : Measurable d) : Measurable fun z => Moderate.cost h q l (x z) (d z) := by
  unfold Moderate.cost
  exact Measurable.ite (measurableSet_le measurable_const hx)
    (((measurable_const.div (measurable_const.mul (hx.pow_const 2))).add
      ((hd.pow_const 2).div (measurable_const.mul hx))).add measurable_const)
    (hx.div_const h)

/-- The total cost on tables is the total cost of the sweep. -/
theorem total_pendants : (pendants β p s h hab e axes q l).total (pendantData β p s h hab) =
    ∑ n, ∑ ω, coin q ω * mean (pendantAction β p a b s h) (fun σ =>
      Moderate.cost h q l
        (look hab (pendantAction β p a b s h) (coordinate (.inr (e n)) a)
          (visited hab (pendantAction β p a b s h) e l ω σ n) σ)
        (look hab (pendantAction β p a b s h)
          (fun η => coordinate (.inr (e n)) a η * coordinate (.inr (e n)) (axes 0).val η)
          (visited hab (pendantAction β p a b s h) e l ω σ n) σ)) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun ω => ?_
  have h1 : (pendants β p s h hab e axes q l).chance ω = coin q (ω ∘ e.symm) := by
    rw [Visit.chance, coin, ← Equiv.prod_comp e]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  have h2 := integral_pendantData hab β p s h (measurable_cost (h := h) (q := q) (l := l)
    (measurable_first hab p e axes (β := β) (s := s) (h := h) (q := q) (l := l) ω n)
    (measurable_second hab p e axes (β := β) (s := s) (h := h) (q := q) (l := l) ω n))
  simp only [first_outer, second_outer] at h2
  rw [h1]
  exact congrArg _ h2

theorem variance_pendants (hc : c ≠ a ∧ c ≠ b) (h0 : axes 0 = ⟨c, hc⟩) :
    ∫ z, (∑ i, (pendants β p s h hab e axes q l).height i z ^ 2 -
        ∫ y, ∑ i, (pendants β p s h hab e axes q l).height i y ^ 2
          ∂(pendantData β p s h hab).law) ^ 2 ∂(pendantData β p s h hab).law =
      covariance (pendantAction β p a b s h) (square c) (square c) := by
  have hm : Measurable fun z : Table (Vertex T) (Residual a b) =>
      ∑ i, (pendants β p s h hab e axes q l).height i z ^ 2 :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply _).pow_const 2
  have h1 (σ : Vertex T → Spin N) :
      ∑ i, (pendants β p s h hab e axes q l).height i (outer a b σ) ^ 2 = square c σ := by
    rw [square, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (σ (.inr (e i))).val (axes 0).val ^ 2 = _
    rw [h0]
  have hF : Continuous (square (N := N) (T := T) c) := continuous_finsetSum _ fun x _ =>
    (continuous_axis (Sum.inr x : Vertex T) c).pow 2
  rw [covariance_eq_mean (Site.continuous_pendant β p s h) hF,
    integral_pendantData hab β p s h ((hm.sub_const _).pow_const 2),
    integral_pendantData hab β p s h hm]
  simp only [h1]

end Total

theorem dyadic_step_ne (k : ℕ) (i : Fin 3) : dyadicProjection k (Pi.single i 1) ≠ 0 := by
  rw [dyadicProjection_step]
  have : Fact (1 < 2 ^ (k + 2)) := ⟨Nat.one_lt_two_pow (by omega)⟩
  intro h
  have h1 := congrFun h i
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- The variance of the total square of an outer coordinate is bounded by the costs of one
sweep through the pendants. -/
theorem sweepBound {β : ℝ} (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    SweepBound hab β c := by
  refine ⟨2 * (16 * (Real.exp 64 + 1)), by positivity,
    fun k e s h p l hs hs1 hh hh1 hp hp1 hl _ => ?_⟩
  obtain ⟨m, axes, hx, h0⟩ := exists_axes ⟨hca, hcb⟩
  let D := pendantData β (dyadicProjection k) s h hab
  let V := pendants β (dyadicProjection k) s h hab e axes p l
  have hJ (j) : 0 ≤ strength (T := DyadicTorus k) β j := by
    rcases j with j | j
    exacts [hβ.le, zero_le_one]
  have hf (i) : 0 ≤ load (T := DyadicTorus k) h i := by
    rcases i with i | i
    exacts [le_rfl, hh.le]
  have hD : D.Valid := valid_model hab (fun j => by
    rcases j with j | j
    · exact fun h => dyadic_step_ne k j.2 (left_eq_add.mp (Sum.inl_injective h))
    · exact Sum.inl_ne_inr) hJ hf fun i => by
      rcases i with i | i
      exacts [le_rfl, hs]
  obtain ⟨ρ, floor, hρ⟩ := exists_density (s := ease s) hab hJ hf
    fun σ i hr => magnet_pos (a := a) (b := b) (dyadicProjection k) hβ.le hh σ hr i
  have hV : V.Valid D (Real.exp 64) :=
    valid_pendants hab hβ.le (dyadicProjection k) hs hs1 hh hh1 hp hp1 hl e axes hx
  have h1 := hV.variance_le hD hρ (Real.exp_pos _).le
  rw [Visit.VarianceBound, variance_pendants hab (dyadicProjection k) e axes ⟨hca, hcb⟩ h0,
    total_pendants, h0] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
