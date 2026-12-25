module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Lift
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import ONModel3D.StatisticalMechanics.ExternalField.Decay.Rotation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! Integration by parts in one outer coordinate of one spin, moderate.md,
section 四. The rotation of a single spin in the plane of a hidden axis `c` and an outer
axis changes only the coordinate `c` and one entry of the table. A bounded measurable
reading with a bounded measurable derivative along the rotation has mean derivative zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open LayerBridge.Capacity (exchange turn Changes current changes_exchange turn_zero turn_other
  hasDerivAt_turn_coord integral_turn continuous_turn turn_measurePreserving)
open PhaseDiagram.Length (inner_pole)
open Large.Plane (Visible energy)
open scoped InnerProductSpace Topology

variable {I E : Type} [Fintype I] {N : ℕ+} {a b c : Fin N}

/-- Measurable and bounded. -/
structure Calm (F : (I → Spin N) → ℝ) : Prop where
  measurable : Measurable F
  bounded : ∃ K, ∀ σ, |F σ| ≤ K

variable {F G H D : (I → Spin N) → ℝ}

omit [Fintype I] in
theorem Calm.add (hF : Calm F) (hG : Calm G) : Calm fun σ => F σ + G σ := by
  obtain ⟨K, hK⟩ := hF.bounded
  obtain ⟨M, hM⟩ := hG.bounded
  exact ⟨hF.measurable.add hG.measurable, K + M, fun σ =>
    (abs_add_le _ _).trans (add_le_add (hK σ) (hM σ))⟩

omit [Fintype I] in
theorem Calm.mul (hF : Calm F) (hG : Calm G) : Calm fun σ => F σ * G σ := by
  obtain ⟨K, hK⟩ := hF.bounded
  obtain ⟨M, hM⟩ := hG.bounded
  exact ⟨hF.measurable.mul hG.measurable, K * M, fun σ => (abs_mul _ _).trans_le
    (mul_le_mul (hK σ) (hM σ) (abs_nonneg _) ((abs_nonneg _).trans (hK σ)))⟩

theorem calm_continuous (hF : Continuous F) : Calm F :=
  ⟨hF.measurable, Record.exists_bound hF⟩

omit [Fintype I] in
theorem continuous_axis (i : I) (k : Fin N) : Continuous fun σ : I → Spin N => (σ i).val k :=
  (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))

theorem calm_outer {g : Table I (Residual a b) → ℝ} (hg : Tame g) :
    Calm fun σ => g (outer a b σ) := by
  obtain ⟨K, hK⟩ := hg.bounded
  exact ⟨hg.measurable.comp (continuous_outer a b).measurable, K, fun σ => hK _ (cube_outer σ)⟩

omit [Fintype I] in
theorem Calm.integrable (hF : Calm F) {μ : Measure (I → Spin N)} [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨K, hK⟩ := hF.bounded
  exact .of_bound hF.measurable.aestronglyMeasurable K (ae_of_all _ hK)

/-- The derivative along a family of rotations has integral zero. -/
theorem integral_changes {k : Fin N} {r : I → ℝ} (hF : Calm F) (hG : Calm G)
    (hd : Changes c k r F G) : ∫ σ, G σ ∂prior I N = 0 := by
  obtain ⟨K, hK⟩ := hG.bounded
  have hm (t : ℝ) : Measurable (turn (I := I) c k r t) :=
    (turn_measurePreserving c k r t).measurable
  have hi : Integrable (fun σ => F (turn c k r 0 σ)) (prior I N) := by
    simp only [turn_zero]
    exact hF.integrable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := prior I N) (x₀ := (0 : ℝ))
    (F := fun t σ => F (turn c k r t σ)) (F' := fun t σ => G (turn c k r t σ))
    (bound := fun _ => K) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF.measurable.comp (hm t)).aestronglyMeasurable) hi
    (hG.measurable.comp (hm 0)).aestronglyMeasurable (ae_of_all _ fun σ t _ => hK _)
    (integrable_const K) (ae_of_all _ fun σ t _ => hd t σ)).2
  have hz := h.unique ((hasDerivAt_const (0 : ℝ) (∫ σ, F σ ∂prior I N)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => integral_turn c k r t F))
  simpa only [turn_zero] using hz

variable [DecidableEq I]

omit [Fintype I] in
/-- The rotation of one spin changes one entry of the table. -/
theorem changes_outer {κ : I × Residual a b} {φ φ' : Table I (Residual a b) → ℝ}
    (hc : c = a ∨ c = b) (hs : ∀ z, HasDerivAt (fun t => φ (Function.update z κ t)) (φ' z) (z κ)) :
    Changes c κ.2.val (Pi.single κ.1 1) (fun σ => φ (outer a b σ))
      (fun σ => (σ κ.1).val c * φ' (outer a b σ)) := by
  have hne (l : Residual a b) : l.val ≠ c := by
    rcases hc with rfl | rfl
    exacts [l.property.1, l.property.2]
  intro t σ
  have hu (r : ℝ) : outer a b (turn c κ.2.val (Pi.single κ.1 1) r σ) =
      Function.update (outer a b (turn c κ.2.val (Pi.single κ.1 1) t σ)) κ
        ((turn c κ.2.val (Pi.single κ.1 1) r σ κ.1).val κ.2.val) := by
    funext l
    by_cases hl : l = κ
    · subst hl
      rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne hl]
      by_cases hi : l.1 = κ.1
      · have hk : l.2.val ≠ κ.2.val := fun h => hl (Prod.ext hi (Subtype.ext h))
        exact (turn_other (hne l.2) hk _ r σ l.1).trans (turn_other (hne l.2) hk _ t σ l.1).symm
      · have h0 (r : ℝ) : turn c κ.2.val (Pi.single κ.1 1) r σ l.1 = σ l.1 := by
          refine Eq.trans ?_ (congrFun (turn_zero c κ.2.val 0 σ) l.1)
          simp only [turn, Pi.single_eq_of_ne hi, mul_zero, Pi.zero_apply]
        simp only [outer, h0]
  have hz := hasDerivAt_turn_coord c κ.2.val κ.2.val (Pi.single κ.1 1) t σ κ.1
  rw [ExternalField.Decay.generator_apply (hne κ.2).symm, ite_eq_left rfl, Pi.single_eq_same,
    one_mul] at hz
  have h := (hs (outer a b (turn c κ.2.val (Pi.single κ.1 1) t σ))).comp t hz
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r =>
    congrArg φ (hu r))).congr_deriv (mul_comm _ _)

/-- One integration by parts with a continuous reading `A` of the spins. -/
theorem mean_parts {κ : I × Residual a b} {φ φ' : Table I (Residual a b) → ℝ}
    {A A' : (I → Spin N) → ℝ} (hc : c = a ∨ c = b) (hs : Smooth κ φ φ') (hA : Continuous A)
    (hA' : Continuous A') (hd : Changes c κ.2.val (Pi.single κ.1 1) A A') (hH : Continuous H)
    (hD : Continuous D) (hh : Changes c κ.2.val (Pi.single κ.1 1) H D) :
    mean H (fun σ => A' σ * φ (outer a b σ) + A σ * ((σ κ.1).val c * φ' (outer a b σ)) +
      A σ * φ (outer a b σ) * D σ) = 0 := by
  have h1 := calm_outer hs.tame
  have h2 := (calm_continuous (continuous_axis κ.1 c)).mul (calm_outer hs.tame')
  have h3 := calm_continuous hH.rexp
  have hz := integral_changes (((calm_continuous hA).mul h1).mul h3)
    ((((calm_continuous hA').mul h1).add ((calm_continuous hA).mul h2)).add
      (((calm_continuous hA).mul h1).mul (calm_continuous hD)) |>.mul h3)
    (c := c) (k := κ.2.val) (r := Pi.single κ.1 1) fun t σ => by
      refine (((hd t σ).fun_mul (changes_outer hc hs.deriv t σ)).fun_mul
        (hh t σ).exp).congr_deriv ?_
      ring
  exact (congrArg (· / partition H) hz).trans (zero_div _)

section Action

variable [Fintype E] (u v : E → I) (J : E → ℝ) (h s : I → ℝ)

/-- The total coupling between two sites. -/
def link (i j : I) : ℝ :=
  ∑ e, J e * ((if u e = i then if v e = j then 1 else 0 else 0) +
    if v e = i then if u e = j then 1 else 0 else 0)

omit [DecidableEq I] in
/-- The potential of the outer coordinates. -/
def easing (a b : Fin N) (s : I → ℝ) (σ : I → Spin N) : ℝ :=
  -∑ i, s i * ∑ k : Residual a b, (σ i).val k.val ^ 2

omit [DecidableEq I] in
theorem continuous_easing (a b : Fin N) (s : I → ℝ) : Continuous (easing a b s) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun k _ =>
    (continuous_axis i k.val).pow 2)).neg

omit [DecidableEq I] in
theorem visible_easing (hab : a ≠ b) (s : I → ℝ) : Visible hab (easing a b s) := fun σ x => by
  unfold easing
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  exact Finset.sum_congr rfl fun k _ => congrArg (· ^ 2)
    (Large.Plane.place_other hab σ x i k.val k.property.1 k.property.2)

/-- The derivative of the energy along the rotation of one spin. The number `f` is the
field along `c`. -/
def drive (a b c : Fin N) (κ : I × Residual a b) (f : ℝ) (σ : I → Spin N) : ℝ :=
  (σ κ.1).val c * (∑ y, link u v J κ.1 y * outer a b σ (y, κ.2) -
      2 * s κ.1 * outer a b σ κ) -
    outer a b σ κ * (∑ y, link u v J κ.1 y * (σ y).val c + f)

theorem continuous_drive (κ : I × Residual a b) (f : ℝ) :
    Continuous (drive u v J s a b c κ f) := by
  have h1 (l : I × Residual a b) : Continuous fun σ : I → Spin N => outer a b σ l :=
    continuous_axis l.1 l.2.val
  exact ((continuous_axis κ.1 c).mul ((continuous_finsetSum _ fun y _ =>
    continuous_const.mul (h1 (y, κ.2))).sub (continuous_const.mul (h1 κ)))).sub
      ((h1 κ).mul ((continuous_finsetSum _ fun y _ =>
        continuous_const.mul (continuous_axis y c)).add continuous_const))

theorem sum_link (i : I) (f : I → ℝ) : ∑ y, link u v J i y * f y =
    ∑ e, J e * ((if u e = i then f (v e) else 0) + if v e = i then f (u e) else 0) := by
  simp only [link, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  by_cases h1 : u e = i <;> by_cases h2 : v e = i <;> simp [h1, h2]

theorem changes_link (c : Fin N) (κ : I × Residual a b) :
    Changes c κ.2.val (Pi.single κ.1 1) (exchange (N := N) u v J) (fun σ =>
      (σ κ.1).val c * ∑ y, link u v J κ.1 y * outer a b σ (y, κ.2) -
        outer a b σ κ * ∑ y, link u v J κ.1 y * (σ y).val c) := by
  intro t σ
  refine (changes_exchange u v J c κ.2.val (Pi.single κ.1 1) t σ).congr_deriv ?_
  generalize turn c κ.2.val (Pi.single κ.1 1) t σ = τ
  have he : (τ κ.1).val c * ∑ y, link u v J κ.1 y * outer a b τ (y, κ.2) -
      outer a b τ κ * ∑ y, link u v J κ.1 y * (τ y).val c =
      ∑ y, link u v J κ.1 y * ((τ κ.1).val c * (τ y).val κ.2.val -
        (τ κ.1).val κ.2.val * (τ y).val c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, outer]
    exact congrArg₂ _ (Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _)
      (Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _)
  refine Eq.trans ?_ he.symm
  beta_reduce
  rw [sum_link, current, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hi (x y : SpinSpace N) :
      ⟪x, (LayerBridge.Capacity.generator c κ.2.val).op y⟫_ℝ =
        y c * x κ.2.val - y κ.2.val * x c := by
    rw [LayerBridge.Capacity.generator, Infrared.planeGenerator_apply, inner_sub_right,
      inner_smul_right, inner_smul_right, real_inner_comm (Length.pole κ.2.val) x,
      real_inner_comm (Length.pole c) x]
    simp only [inner_pole]
  rw [hi, Pi.single_apply, Pi.single_apply]
  by_cases h1 : u e = κ.1 <;> by_cases h2 : v e = κ.1 <;>
    simp only [h1, h2, ite_true, ite_false] <;> ring

end Action

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
