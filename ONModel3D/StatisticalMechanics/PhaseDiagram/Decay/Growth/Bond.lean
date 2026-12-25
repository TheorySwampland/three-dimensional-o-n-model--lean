module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeEnergy

/-! Strict positivity of the charges on the first bond. In the periodic states the
bond is taken out of the weight, its power series is bounded below by one term,
and the bound does not depend on the volume. The angular terms are those of
Critical/ChargeEnergy.lean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory Filter
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.Critical.AngularCharge
open Chain (continuous_labels table_eq)
open scoped ComplexConjugate ComplexOrder InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

section Torus

variable {T : Type} [AddCommGroup T] [Fintype T] {hij : i ≠ j}

private theorem table_torus (π : Site →+ T) (P M : Multiset Site) :
    table i j (torusState N β π) P M =
      (∫ η, labels i j P M (extendPeriod π η) ∂(torusLaw N β π).toMeasure).re := by
  have hc := continuous_labels i j P M
  rw [table_eq, torusState,
    integral_periodLaw π _ (F := fun σ => (labels i j P M σ).re) (Complex.continuous_re.comp hc)]
  exact integral_re ((hc.comp (continuous_extendPeriod N π)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

private theorem series_labels (hij : i ≠ j) (π : Site →+ T) (P M : Multiset Site) :
    Series hij fun η : T → Spin N => labels i j P M (extendPeriod π η) := by
  refine Series.mul ?_ ?_
  · induction P using Multiset.induction_on with
    | empty => simpa using Series.one hij
    | cons a P h => simpa [extendPeriod] using (Term.positive hij (π a)).series.mul h
  · induction M using Multiset.induction_on with
    | empty => simpa using Series.one hij
    | cons a P h => simpa [extendPeriod] using (Term.positive hij (π a)).conjugate.series.mul h

/-- The part of the edge which carries a charge from `x` to `y`. -/
private def loop (i j : Fin N) (x y : T) (η : T → Spin N) : ℂ :=
  ((1/2 : ℝ) : ℂ) * (conj (coord i j (η x)) * coord i j (η y))

omit [AddCommGroup T] in
private theorem series_loop (hij : i ≠ j) (x y : T) : Series hij (loop i j x y) :=
  ((Term.positive hij x).conjugate.mul (Term.positive hij y)).series.scale (by norm_num)

omit [AddCommGroup T] in
private theorem series_edge_sub (hij : i ≠ j) (x y : T) :
    Series hij fun η => (↑⟪(η x).val, (η y).val⟫_ℝ : ℂ) - loop i j x y η := by
  have hq : Series hij (fun η : T → Spin N =>
      ∑ k ∈ (Finset.univ.erase i).erase j, (↑((η x).val k) : ℂ) * ↑((η y).val k)) := by
    refine Series.sum _ (fun k η => (↑((η x).val k) : ℂ) * ↑((η y).val k)) fun k hk => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact ((Term.other hij x hk.2 hk.1).mul (Term.other hij y hk.2 hk.1)).series
  refine ((((Term.positive hij x).mul (Term.positive hij y).conjugate).series.scale
    (by norm_num : (0:ℝ) ≤ 1/2)).add hq).congr fun η => ?_
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have he := circular_edge i j (η x) (η y)
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj]
  simp only [star_trivial, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, loop] at he ⊢
  linear_combination he

private theorem weight_sub (hij : i ≠ j) (hb : 0 ≤ β) (π : Site →+ T) :
    Weight hij fun η => density N β π η *
      Complex.exp (-(β * (↑⟪(η 0).val, (η (π (axis 1))).val⟫_ℝ : ℂ))) := by
  classical
  let f (e : T × Fin 3) (η : T → Spin N) : ℂ :=
    ↑⟪(η e.1).val, (η (e.1 + π (Pi.single e.2 1))).val⟫_ℝ
  have hs : Series hij fun η => ∑ e ∈ Finset.univ.erase ((0, 0) : T × Fin 3), f e η :=
    Series.sum _ f fun _ _ => Series.edge hij _ _
  have hp := (((hs.scale hb).exp.scale (inv_nonneg.mpr (torusPartition_pos N β π).le)).act
    (Weight.one hij))
  convert hp using 2 with η
  have he : (torusEnergy π η : ℂ) = f (0, 0) η +
      ∑ e ∈ Finset.univ.erase ((0, 0) : T × Fin 3), f e η := by
    rw [Finset.add_sum_erase _ (fun e => f e η) (Finset.mem_univ _), Fintype.sum_prod_type]
    simp only [torusEnergy, Complex.ofReal_sum, f]
  have h0 : f (0, 0) η = ↑⟪(η 0).val, (η (π (axis 1))).val⟫_ℝ := by
    simp [f, axis]
  rw [density, torusWeight, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul, he, ← h0,
    mul_one, Complex.ofReal_inv, div_mul_eq_mul_div, ← Complex.exp_add, div_eq_mul_inv, mul_comm]
  congr 2
  ring

private theorem torus_lower (hij : i ≠ j) (hb : 0 ≤ β) (π : Site →+ T) {k : ℕ} (hk : k ≠ 0) :
    (β / k / 2) ^ k * Real.exp (-β) *
        ∫ σ, (‖coord i j (σ 0)‖ * ‖coord i j (σ (axis 1))‖) ^ (2 * k)
          ∂(torusState N β π).toMeasure ≤
      table i j (torusState N β π) (.replicate k 0) (.replicate k (axis 1)) := by
  let x := π (axis 1)
  let E (η : T → Spin N) : ℝ := ⟪(η 0).val, (η x).val⟫_ℝ
  let D (η : T → Spin N) : ℝ := torusWeight β π η / torusPartition N β π
  let q (η : T → Spin N) : ℝ := (‖coord i j (η 0)‖ * ‖coord i j (η x)‖) ^ (2 * k)
  let L (η : T → Spin N) := labels i j (.replicate k 0) (.replicate k (axis 1)) (extendPeriod π η)
  have hz (y : T) : Continuous fun η : T → Spin N => coord i j (η y) :=
    (continuous_coord i j).comp (continuous_apply y)
  have hq : Continuous q := ((hz 0).norm.mul (hz x).norm).pow _
  have hD : Continuous D := (continuous_torusWeight N β π).div_const _
  have hE : Continuous E := (continuous_subtypeVal.comp (continuous_apply 0)).inner
    (continuous_subtypeVal.comp (continuous_apply x))
  have hi {f : (T → Spin N) → ℝ} (hf : Continuous f) : Integrable f (spinProduct N T) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hE1 (η) : E η ≤ 1 := by
    simpa [norm_eq_of_mem_sphere] using real_inner_le_norm (η 0).val (η x).val
  have hD0 (η) : 0 ≤ D η := div_nonneg (Real.exp_pos _).le (torusPartition_pos N β π).le
  have hP := (series_labels hij π (.replicate k 0) (.replicate k (axis 1))).act
    (weight_sub hij hb π)
  have hc : 0 ≤ β / k := by positivity
  let f (_ : Fin k) (η : T → Spin N) : ℂ := ((β / k : ℝ) : ℂ) * (E η : ℂ)
  let g (_ : Fin k) (η : T → Spin N) : ℂ := ((β / k : ℝ) : ℂ) * loop i j 0 x η
  have hf (a) : Series hij (f a) := (Series.edge hij 0 x).scale hc
  have hg (a) : Series hij (g a) := (series_loop hij 0 x).scale hc
  have hd := ((Series.prod_sub Finset.univ g f hg hf fun a =>
    ((series_edge_sub hij 0 x).scale hc).congr fun η => mul_sub _ _ _).act hP).integral_nonneg
  have hc' (F : Fin k → (T → Spin N) → ℂ) (hF : ∀ a, Series hij (F a)) :=
    ((Series.prod Finset.univ F fun a _ => hF a).act hP).cont.integrable_of_hasCompactSupport
      (μ := spinProduct N T) (.of_compactSpace _)
  simp only [sub_mul] at hd
  rw [integral_sub (hc' f hf) (hc' g hg), sub_nonneg] at hd
  have hm := hd.trans (Series.prod_le_exp_sum f hf hP)
  have hl (η) : (∏ a, g a η) * (L η * (density N β π η *
      Complex.exp (-(β * (E η : ℂ))))) =
      (((β / k / 2) ^ k * (q η * D η * Real.exp (-(β * E η))) : ℝ) : ℂ) := by
    have h0 (z : ℂ) : (conj z) ^ k * z ^ k = ((‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
      rw [← mul_pow, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
      push_cast
      rfl
    have h1 := h0 (coord i j (η 0))
    have h2 := h0 (coord i j (η x))
    simp only [g, L, labels, loop, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Multiset.map_replicate, Multiset.prod_replicate, extendPeriod, map_zero, q, density,
      mul_pow, Complex.ofReal_mul, D, Complex.ofReal_exp, Complex.ofReal_neg, ← h1, ← h2, x]
    push_cast
    ring
  have hr (η) : Complex.exp (∑ a, f a η) * (L η * (density N β π η *
      Complex.exp (-(β * (E η : ℂ))))) = L η * density N β π η := by
    have hs : ∑ a, f a η = β * (E η : ℂ) := by
      have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hs, Complex.exp_neg]
    field_simp
  have hm' := (integral_congr_ae (.of_forall hl)).symm.trans_le
    (hm.trans_eq (integral_congr_ae (.of_forall hr)))
  rw [integral_complex_ofReal, ← integral_torus_complex] at hm'
  have hm'' := (Complex.le_def.mp hm').1
  rw [Complex.ofReal_re, ← table_torus] at hm''
  refine le_trans ?_ hm''
  have hT := integral_periodLaw π (torusLaw N β π)
    (F := fun σ => (‖coord i j (σ 0)‖ * ‖coord i j (σ (axis 1))‖) ^ (2 * k))
    (((continuous_site i j 0).norm.mul (continuous_site i j (axis 1)).norm).pow _)
  have hT' : (∫ η, q η ∂(torusLaw N β π).toMeasure) = ∫ η, q η * D η ∂spinProduct N T := by
    rw [integral_torusLaw, ← integral_div]
    simp only [D, mul_div_assoc]
  simp only [extendPeriod, map_zero] at hT
  rw [torusState, hT, hT', mul_assoc, integral_const_mul, ← integral_const_mul (Real.exp (-β))]
  refine mul_le_mul_of_nonneg_left (integral_mono ((hi (hq.mul hD)).const_mul _)
    (hi ((hq.mul hD).mul (hE.const_mul β).neg.rexp)) fun η => ?_) (by positivity)
  dsimp only
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg ((mul_le_mul_of_nonneg_left (hE1 η) hb).trans_eq (mul_one β))))
    (mul_nonneg (by positivity) (hD0 η))

end Torus

/-- The first step on the axis carries every charge. -/
theorem charge_step_pos (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {k : ℕ} (hk : k ≠ 0)
    (hp : 0 < charge i j 1 ν (axis 1)) : 0 < charge i j k ν (axis 1) := by
  let F : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => (‖coord i j (σ 0)‖ * ‖coord i j (σ (axis 1))‖) ^ (2 * k),
      ((continuous_site i j 0).norm.mul (continuous_site i j (axis 1)).norm).pow _⟩
  have hl := le_of_tendsto_of_tendsto
    ((((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp
      (Chain.torus_limit h)).const_mul ((β / k / 2) ^ k * Real.exp (-β)))
    (Chain.table_limit h i j (.replicate k 0) (.replicate k (axis 1)))
    (.of_forall fun n => torus_lower hij h.pos.le (dyadicProjection n) hk)
  rw [table_replicate h.stationary, sub_zero] at hl
  refine lt_of_lt_of_le (mul_pos ?_ ?_) hl
  · have := h.pos
    have : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    positivity
  have hF (σ) : 0 ≤ F σ := by change 0 ≤ (_ : ℝ) ^ _; positivity
  refine (integral_nonneg hF).lt_of_ne' fun h0 => hp.ne' ?_
  have hz := (integral_eq_zero_iff_of_nonneg hF
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mp h0
  rw [charge, integral_eq_zero_of_ae, Complex.zero_re]
  filter_upwards [hz] with σ hσ
  have hn : ‖coord i j (σ 0)‖ * ‖coord i j (σ (axis 1))‖ = 0 :=
    (pow_eq_zero_iff (by omega : 2 * k ≠ 0)).mp hσ
  rw [Pi.zero_apply, ← norm_eq_zero, pow_one, pow_one, norm_mul, RCLike.norm_conj, hn]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
