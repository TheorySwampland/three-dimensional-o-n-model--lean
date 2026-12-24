module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Residual
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Insertion
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Averages of the translates of a law over large boxes. If the law has a
density against a Gibbs state which is bounded by the exponential of a number
small against the volume of the box, then every limit of the averages is a
translation-invariant Gibbs state, continuity/stem.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (window residual residual_depends
  integral_residual_shift)
open scoped ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν P : ProbabilityMeasure (SpinConfiguration N)}

theorem ball_nonempty (c : Site) (R : ℕ) : (move c (box R)).Nonempty := by
  rw [← Finset.card_pos, move, Finset.card_map, Pressure.box_card]
  positivity

theorem ball_card (c : Site) (R : ℕ) : (move c (box R)).card = (2 * R + 1) ^ 3 := by
  rw [move, Finset.card_map, Pressure.box_card]

/-- The average of the translates of a law over a box. -/
def averaged (P : ProbabilityMeasure (SpinConfiguration N)) (c : Site) (R : ℕ) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨((move c (box R)).card : ℝ≥0∞)⁻¹ • ∑ z ∈ move c (box R), P.toMeasure.map (shift z), by
    constructor
    rw [smul_apply, FunLike.coe_sum, Finset.sum_apply]
    have h (z : Site) : P.toMeasure.map (shift z) Set.univ = 1 := by
      rw [Measure.map_apply (continuous_shift z).measurable .univ, Set.preimage_univ, measure_univ]
    simp only [h, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (ball_nonempty c R).card_pos.ne')
      (ENNReal.natCast_ne_top _)⟩

theorem lintegral_averaged (P : ProbabilityMeasure (SpinConfiguration N)) (c : Site) (R : ℕ)
    {F : SpinConfiguration N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ, F σ ∂(averaged P c R).toMeasure = ((move c (box R)).card : ℝ≥0∞)⁻¹ *
      ∑ z ∈ move c (box R), ∫⁻ σ, F (shift z σ) ∂P.toMeasure := by
  change ∫⁻ σ, F σ ∂(((move c (box R)).card : ℝ≥0∞)⁻¹ • ∑ z ∈ move c (box R), _) = _
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun z _ =>
    lintegral_map hF (continuous_shift z).measurable)

theorem integral_averaged (P : ProbabilityMeasure (SpinConfiguration N)) (c : Site) (R : ℕ)
    {F : SpinConfiguration N → ℝ} (hF : Measurable F)
    (hi : ∀ z, Integrable (fun σ => F (shift z σ)) P.toMeasure) :
    ∫ σ, F σ ∂(averaged P c R).toMeasure = ((move c (box R)).card : ℝ)⁻¹ *
      ∑ z ∈ move c (box R), ∫ σ, F (shift z σ) ∂P.toMeasure := by
  change ∫ σ, F σ ∂(((move c (box R)).card : ℝ≥0∞)⁻¹ • ∑ z ∈ move c (box R), _) = _
  have hm (z : Site) : Integrable F (P.toMeasure.map (shift z)) :=
    (integrable_map_measure hF.aestronglyMeasurable
      (continuous_shift z).measurable.aemeasurable).mpr (hi z)
  rw [integral_smul_measure, integral_finsetSum_measure fun z _ => hm z, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun z _ => integral_map
    (continuous_shift z).measurable.aemeasurable hF.aestronglyMeasurable)

theorem integral_averaged_continuous (P : ProbabilityMeasure (SpinConfiguration N)) (c : Site)
    (R : ℕ) {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    ∫ σ, F σ ∂(averaged P c R).toMeasure = ((move c (box R)).card : ℝ)⁻¹ *
      ∑ z ∈ move c (box R), ∫ σ, F (shift z σ) ∂P.toMeasure :=
  integral_averaged P c R hF.measurable fun z =>
    (hF.comp (continuous_shift z)).integrable_of_hasCompactSupport (.of_compactSpace _)

variable {Λ S : Finset Site}

/-- Residuals at separated places have a product of independent type. -/
theorem product_residual (hν : IsGibbsState β ν) (Λ : Finset Site) (F : C(Pattern N S, ℝ))
    (A : Finset Site) (hA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      Disjoint (move a' (window Λ S)) (move a Λ)) (b c : ℝ) :
    ∫ σ, ∏ a ∈ A, (b + c * residual β Λ F (shift a σ)) ∂ν.toMeasure = b ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    let Z := residual β Λ F
    let G (σ : SpinConfiguration N) := ∏ j ∈ A, (b + c * Z (shift j σ))
    have hc : Continuous G := continuous_finsetProd _ fun j _ =>
      continuous_const.add (continuous_const.mul (Z.continuous.comp (continuous_shift _)))
    have he (σ η) : G (fillRegion (move a Λ) σ η) = G σ := by
      refine Finset.prod_congr rfl fun j hj => congrArg (fun z => b + c * z)
        (residual_depends β Λ F fun x hx => ?_)
      have hn : j + x ∉ move a Λ := fun hm => Finset.disjoint_left.mp
        (hA a (Finset.mem_insert_self a A) j (Finset.mem_insert_of_mem hj)
          fun h => ha (h ▸ hj)) ((mem_move _ x).mpr hx) hm
      exact dite_eq_right hn
    have hz := integral_residual_shift hν Λ F a hc he
    have hi₁ := hc.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
    have hi₂ : Integrable (fun σ => Z (shift a σ) * G σ) ν.toMeasure :=
      ((Z.continuous.comp (continuous_shift a)).mul hc).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h1 (σ : SpinConfiguration N) : ∏ j ∈ insert a A, (b + c * Z (shift j σ)) =
        b * G σ + c * (Z (shift a σ) * G σ) := by
      rw [Finset.prod_insert ha]
      ring
    simp only [Z] at h1
    simp only [h1]
    rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul,
      hz, mul_zero, add_zero, Finset.card_insert_of_notMem ha, pow_succ',
      ih fun x hx y hy => hA x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)]

/-- Places in the same residue class are separated. -/
theorem separated_class {r : ℕ} (hr : window Λ S ⊆ box r) {a a' : Site} (hn : a ≠ a')
    (h : ∀ i, ((a i : ℤ) : ZMod (2 * r + 1)) = (a' i : ZMod (2 * r + 1))) :
    Disjoint (move a' (window Λ S)) (move a Λ) := by
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨w', hw', he⟩ := Finset.mem_map.mp hy'
  have hb (x : Site) (hx : x ∈ box r) (i : Fin 3) : -(r:ℤ) ≤ x i ∧ x i ≤ r := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    exact hx i
  have h1 := hb w (hr hw)
  have h2 := hb w' (hr (Finset.mem_union_left _ (subset_neighborhood Λ hw')))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have h3 : a i + w' i = a' i + w i := congrFun he i
  have h4 : ((2 * r + 1 : ℕ) : ℤ) ∣ a' i - a i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i)
  have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by
    rw [abs_lt]
    have := h1 i
    have := h2 i
    push_cast
    constructor <;> omega)
  exact hi (by omega)

/-- The cost of an event is shared by all translates of a separated reading. -/
theorem sum_log_le (hν : IsGibbsState β ν) (F : C(Pattern N S, ℝ)) {r : ℕ}
    (hr : window Λ S ⊆ box r) {K : ℝ} (hP : ∀ G : SpinConfiguration N → ℝ, Continuous G →
      (∀ σ, 0 ≤ G σ) → ∫ σ, G σ ∂P.toMeasure ≤ Real.exp K * ∫ σ, G σ ∂ν.toMeasure)
    {b c : ℝ} (hb : 0 < b) (hp : ∀ σ, 0 < b + c * residual β Λ F σ) (Q : Finset Site) :
    ∑ z ∈ Q, ∫ σ, Real.log (b + c * residual β Λ F (shift z σ)) ∂P.toMeasure ≤
      (2 * r + 1) ^ 3 * K + Q.card * Real.log b := by
  classical
  let D (z : Site) (σ : SpinConfiguration N) := b + c * residual β Λ F (shift z σ)
  have hD (z) : Continuous (D z) := continuous_const.add (continuous_const.mul
    ((residual β Λ F).continuous.comp (continuous_shift z)))
  have hD0 (z σ) : 0 < D z σ := hp (shift z σ)
  have hl (z) : Continuous fun σ => Real.log (D z σ) := (hD z).log fun σ => (hD0 z σ).ne'
  have hint {G : SpinConfiguration N → ℝ} (hG : Continuous G) : Integrable G P.toMeasure :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have key (A : Finset Site) (hA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      Disjoint (move a' (window Λ S)) (move a Λ)) :
      ∑ z ∈ A, ∫ σ, Real.log (D z σ) ∂P.toMeasure ≤ K + A.card * Real.log b := by
    have hs : Continuous fun σ => ∑ z ∈ A, Real.log (D z σ) :=
      continuous_finsetSum _ fun z _ => hl z
    have hj := convexOn_exp.map_integral_le (μ := P.toMeasure) Real.continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) (hint hs) (hint hs.rexp)
    have h1 : ∫ σ, Real.exp (∑ z ∈ A, Real.log (D z σ)) ∂P.toMeasure ≤
        Real.exp K * b ^ A.card := by
      have h2 (σ) : Real.exp (∑ z ∈ A, Real.log (D z σ)) = ∏ z ∈ A, D z σ := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun z _ => Real.exp_log (hD0 z σ)
      simp only [h2]
      refine (hP _ (continuous_finsetProd _ fun z _ => hD z)
        fun σ => Finset.prod_nonneg fun z _ => (hD0 z σ).le).trans_eq ?_
      exact congrArg _ (product_residual hν Λ F A hA b c)
    have h3 := Real.log_le_log (Real.exp_pos _) (hj.trans h1)
    rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (pow_pos hb _).ne', Real.log_exp,
      Real.log_pow, integral_finsetSum _ fun z _ => hint (hl z)] at h3
    exact h3
  let κ (z : Site) (i : Fin 3) : ZMod (2 * r + 1) := (z i : ZMod (2 * r + 1))
  rw [← Finset.sum_fiberwise Q κ]
  refine (Finset.sum_le_sum fun s _ => key (Q.filter (κ · = s)) fun a ha a' ha' hn =>
    separated_class hr hn fun i => ?_).trans_eq ?_
  · exact congrFun ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha').2.symm) i
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise fun z _ => Finset.mem_coe.mpr (Finset.mem_univ (κ z))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
