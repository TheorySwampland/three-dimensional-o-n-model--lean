module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Star
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Shallow
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Centre
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Near
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The product of the two mean signs, divided by the amplitudes, is at most
exp (-r) with a probability below exp (-p r) for every p below three. The
amplitudes at the two sites themselves do not enter, and the amplitudes around
them are paid with exponents close to p / 3, continuity/stem.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude magnet IsAligned)
open Mark (Axes)
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {E : Axes N}
  {σ : SpinConfiguration N}

/-- The costs of the means of one colour drop along each step. -/
theorem drops_single {a : Site → ℝ} (hβ : 0 < β) (ha : IsInner a) (hm : ∀ x, 0 < magnet β 0 a x) :
    Drops (depth β a) (fun x => 2 * toll a x) (bondCost β) :=
  ⟨bondCost_nonneg hβ, fun x => mul_nonneg zero_le_two (toll_nonneg ha x),
    fun x _ hy => depth_step hβ ha (hm x) hy⟩

/-- The cost of a mean sign divided by its amplitude, with shallow ends of the paths. -/
theorem sign_cost_le {a : Site → ℝ} (hβ : 0 < β) (ha : IsInner a) (hm : ∀ x, 0 < magnet β 0 a x)
    {x : Site} {n : ℕ} (hn : 1 ≤ n) {A : Finset Site} (hA : move x (box (2 * n + 1)) ⊆ A) {M : ℝ}
    (hM : ∀ i ∈ compass, ∑ y ∈ fanCube (beside x i) i.1 i.2 n, depth β a y ≤ M * (n:ℝ) ^ 3) :
    -Real.log (magnet β 0 a x / a x) ≤
      (4 * n + 1) * bondCost β + 2 * ∑ y ∈ A, starWeight x n y * toll a y + M := by
  have h := (drops_single hβ ha hm).star hn (fun y hy => ratio_step hβ ha (hm x) hy) hA hM
  simpa only [mul_left_comm _ (2:ℝ), ← Finset.mul_sum] using h

/-- The probability of a large cost of the two mean signs at one scale. -/
theorem real_ratio_le {p P θ C r t Q : ℝ} {n : ℕ} (hβ : 0 < β) (hP : 0 < P) (hn : 1 ≤ n)
    (hθ : 2 * P * (1 / 6 + 2 / n) ≤ θ)
    (hp : ∀ᵐ σ ∂ν.toMeasure, IsInner (amplitude E.p σ) ∧ ∀ x, 0 < magnet β 0 (amplitude E.p σ) x)
    (hq : ∀ᵐ σ ∂ν.toMeasure, IsInner (amplitude E.q σ) ∧ ∀ x, 0 < magnet β 0 (amplitude E.q σ) x)
    (hexp : ∀ (S : Finset Site) (A B : Site → ℝ), (∀ x ∈ S, A x ∈ Set.Icc 0 θ) →
      (∀ x ∈ S, B x ∈ Set.Icc 0 θ) → ∫⁻ σ, ENNReal.ofReal (Real.exp (∑ x ∈ S,
        (A x * toll (amplitude E.p σ) x + B x * toll (amplitude E.q σ) x))) ∂ν.toMeasure ≤
          ENNReal.ofReal (Real.exp (C * ∑ x ∈ S, (A x + B x))))
    (hdeep : ∀ (c : Site) (S : Finset Site), S ⊆ move c (box (2 * n + 1)) → S.card = n ^ 3 →
      ν.toMeasure.real (deep β t E.p S) ≤ Q ∧ ν.toMeasure.real (deep β t E.q S) ≤ Q)
    (hsum : P * (16 * C * n + (8 * n + 2) * bondCost β + 2 * t) ≤ (P - p) * r) (x y : Site) :
    ν.toMeasure.real {σ | r ≤ -Real.log (ratio β E x y σ)} ≤ 12 * Q + Real.exp (-(p * r)) := by
  let S := move x (box (2 * n + 1)) ∪ move y (box (2 * n + 1))
  let A (z : Site) : ℝ := 2 * P * starWeight x n z
  let B (z : Site) : ℝ := 2 * P * starWeight y n z
  have hmem (x z : Site) : 2 * P * starWeight x n z ∈ Set.Icc 0 θ :=
    ⟨mul_nonneg (by positivity) (starWeight_nonneg x n z),
      (mul_le_mul_of_nonneg_left (starWeight_le hn x z) (by positivity)).trans hθ⟩
  have h1 := hexp S A B (fun z _ => hmem x z) fun z _ => hmem y z
  have hAB : ∑ z ∈ S, (A z + B z) = 16 * P * n := by
    simp only [A, B]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_starWeight hn Finset.subset_union_left, sum_starWeight hn Finset.subset_union_right]
    ring
  rw [hAB] at h1
  have hm : Measurable fun σ : SpinConfiguration N => ∑ z ∈ S,
      (A z * toll (amplitude E.p σ) z + B z * toll (amplitude E.q σ) z) :=
    Finset.measurable_sum _ fun z _ =>
      ((measurable_toll E.p z).const_mul _).add ((measurable_toll E.q z).const_mul _)
  have h2 := real_le_of_exp hm.aemeasurable h1 (P * (r - (8 * n + 2) * bondCost β - 2 * t))
  let Z (i : Fin 3 × ℤ) : Set (SpinConfiguration N) :=
    deep β t E.p (fanCube (beside x i) i.1 i.2 n) ∪ deep β t E.q (fanCube (beside y i) i.1 i.2 n)
  have hZ (i : Fin 3 × ℤ) (hi : i ∈ compass) : ν.toMeasure.real (Z i) ≤ Q + Q := by
    have hc := card_fanCube (n := n) (z := beside x i) (k := i.1) (compass_sign hi)
    have hc' := card_fanCube (n := n) (z := beside y i) (k := i.1) (compass_sign hi)
    exact (measureReal_union_le _ _).trans (add_le_add
      (hdeep x _ ((fanCube_subset (compass_sign hi) _ _ _).trans (beside_subset hi x _)) hc).1
      (hdeep y _ ((fanCube_subset (compass_sign hi) _ _ _).trans (beside_subset hi y _)) hc').2)
  have hsub : ∀ᵐ σ ∂ν.toMeasure, σ ∈ {σ | r ≤ -Real.log (ratio β E x y σ)} →
      σ ∈ (⋃ i ∈ compass, Z i) ∪ {σ | P * (r - (8 * n + 2) * bondCost β - 2 * t) ≤ ∑ z ∈ S,
        (A z * toll (amplitude E.p σ) z + B z * toll (amplitude E.q σ) z)} := by
    filter_upwards [hp, hq] with σ e1 e2 e3
    by_cases hσ : σ ∈ ⋃ i ∈ compass, Z i
    · exact .inl hσ
    right
    simp only [Set.mem_iUnion, not_exists] at hσ
    have h3 (i : Fin 3 × ℤ) (hi : i ∈ compass) := hσ i hi
    simp only [Z, deep, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h3
    have h4 := sign_cost_le (x := x) (A := S) hβ e1.1 e1.2 hn Finset.subset_union_left (M := t)
      fun i hi => by
        have h5 := (h3 i hi).1.le
        rw [card_fanCube (compass_sign hi)] at h5
        exact_mod_cast h5
    have h5 := sign_cost_le (x := y) (A := S) hβ e2.1 e2.2 hn Finset.subset_union_right (M := t)
      fun i hi => by
        have h5 := (h3 i hi).2.le
        rw [card_fanCube (compass_sign hi)] at h5
        exact_mod_cast h5
    have h6 : -Real.log (ratio β E x y σ) = -Real.log (magnet β 0 (amplitude E.p σ) x /
        amplitude E.p σ x) + -Real.log (magnet β 0 (amplitude E.q σ) y / amplitude E.q σ y) := by
      rw [ratio, Real.log_mul (div_pos (e1.2 x) (e1.1 x).1).ne' (div_pos (e2.2 y) (e2.1 y).1).ne',
        neg_add]
    have h7 : ∑ z ∈ S, (A z * toll (amplitude E.p σ) z + B z * toll (amplitude E.q σ) z) =
        P * (2 * ∑ z ∈ S, starWeight x n z * toll (amplitude E.p σ) z +
          2 * ∑ z ∈ S, starWeight y n z * toll (amplitude E.q σ) z) := by
      simp only [A, B, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    change P * _ ≤ _
    rw [h7]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    have h8 : r ≤ -Real.log (ratio β E x y σ) := e3
    linarith only [h4, h5, h6, h8]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ (h2.trans (Real.exp_le_exp.mpr ?_))))
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hZ).trans_eq ?_)
    rw [compass_card, nsmul_eq_mul]
    push_cast
    ring
  · linarith only [hsum]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
