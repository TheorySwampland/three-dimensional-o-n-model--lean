module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Times

/-! The mean reciprocal weight as a sum of contributions from individual tubes.
Within any one tube their sum is bounded by the mass of a hit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark
open scoped Classical ENNReal Topology

variable {m k : ℕ} {α κ : ℝ} {x x' : Cell} (B : Board m)

/-- Time in one tube, with the normalization of the marked labels. -/
def duration (α : ℝ) (g a : ℕ) (x : Cell) (t : Clock m) : ℝ :=
  factor α a * ∑ z ∈ tube g a x, B.spent z t

theorem duration_nonneg (hα : 0 < α) (g a : ℕ) (x : Cell) (t : Clock m) :
    0 ≤ duration B α g a x t :=
  mul_nonneg (factor_nonneg hα a) (sum_nonneg fun _ _ => B.spent_nonneg _ _)

theorem continuous_duration (α : ℝ) (g a : ℕ) (x : Cell) : Continuous (duration B α g a x) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => B.continuous_spent _)

theorem continuous_inverse (hα : 0 < α) (hκ : 0 < κ) (g a : ℕ) (x : Cell) :
    Continuous fun t => (duration B α g a x t + κ)⁻¹ :=
  ((continuous_duration B α g a x).add continuous_const).inv₀
    fun t => (add_pos_of_nonneg_of_pos (duration_nonneg B hα g a x t) hκ).ne'

/-- Contribution at a first cell for a lattice root y. -/
def costAt (α κ : ℝ) (g a : ℕ) (x : Cell) (y : Site) : ℝ :=
  ∫ t, B.spent x t * (duration B α g a x t + κ)⁻¹ ∂B.kernel y

theorem costAt_nonneg (hα : 0 < α) (hκ : 0 < κ) (g a : ℕ) (x : Cell) (y : Site) :
    0 ≤ costAt B α κ g a x y := integral_nonneg fun _ => mul_nonneg (B.spent_nonneg _ _)
  (inv_nonneg.mpr (add_nonneg (duration_nonneg B hα _ _ _ _) hκ.le))

/-- The contribution of a single tube scale, over the pairs of cells. -/
def signal (α κ : ℝ) (g a : ℕ) (P : Finset Cell) : ℝ :=
  ∑ x' ∈ P, ∑ y ∈ B.sites, B.cost (mirror x') y * ∑ x ∈ P, costAt B α κ g a x y

theorem hit_eq (hα : 0 < α) (hκ : 0 < κ) (g : ℕ) (q : Fin k → ℕ) (P : Finset Cell) :
    (B.read hα g q P).hit κ = Law.avg (fun i => signal B α κ g (q i) P) := by
  let F : Record m → Fin k → ℝ := fun p i => (duration B α g (q i) p.2.1 p.1 + κ)⁻¹
  have h (i : Fin k) := B.integral_joint P (F := fun p => F p i)
    (fun x _ => continuous_inverse B hα hκ g (q i) x)
  refine (Law.integral_avg (Y := F) fun i => (h i).1).2.trans ?_
  refine congrArg Law.avg (funext fun i => ?_)
  rw [(h i).2, signal, sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; rfl

/-- The sites sampled by the tube. -/
def sites (g a : ℕ) (x : Cell) : Finset Site :=
  B.sites.filter fun y => ∃ z ∈ tube g a x, B.cost z y ≠ 0

/-- The paths meeting a finite set of sites. -/
def meets (m : ℕ) (S : Finset Site) : Set (Clock m) := {t | ¬ ∀ y ∈ S, time y t = 0}

theorem measurable_meets (m : ℕ) (S : Finset Site) : MeasurableSet (meets m S) := by
  have h : MeasurableSet {t : Clock m | ∀ y ∈ S, time y t = 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (continuous_time y).measurable measurable_const
  exact h.compl

theorem spent_zero {g a : ℕ} {t : Clock m} (ht : t ∉ meets m (sites B g a x))
    {z : Cell} (hz : z ∈ tube g a x) : B.spent z t = 0 := by
  have h : ∀ y ∈ sites B g a x, time y t = 0 := not_not.mp ht
  refine sum_eq_zero fun y hy => ?_
  by_cases hc : B.cost z y = 0
  · rw [hc, zero_mul]
  · rw [h y (mem_filter.mpr ⟨hy, z, hz, hc⟩), mul_zero]

theorem tube_cost_le (hα : 0 < α) (hκ : 0 < κ) (g a : ℕ) (x : Cell) (y : Site) :
    factor α a * ∑ z ∈ tube g a x, costAt B α κ g a z y ≤
      (B.kernel y).real (meets m (sites B g a x)) := by
  let S := meets m (sites B g a x)
  have hs := measurable_meets m (sites B g a x)
  let F (z : Cell) (t : Clock m) := B.spent z t * (duration B α g a z t + κ)⁻¹
  have hi (z) : Integrable (F z) (B.kernel y) :=
    ((B.continuous_spent z).mul (continuous_inverse B hα hκ g a z)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 (t : Clock m) : factor α a * ∑ z ∈ tube g a x, F z t ≤ S.indicator (fun _ => (1 : ℝ)) t := by
    have he (z) (hz : z ∈ tube g a x) : duration B α g a z t = duration B α g a x t :=
      by rw [duration, duration, tube_eq hz]
    unfold F
    rw [sum_congr rfl (g := fun z => B.spent z t * (duration B α g a x t + κ)⁻¹)
      fun z hz => by rw [he z hz]]
    rw [← sum_mul, ← mul_assoc]
    change duration B α g a x t * (duration B α g a x t + κ)⁻¹ ≤ _
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, ← div_eq_mul_inv,
        div_le_one (add_pos_of_nonneg_of_pos (duration_nonneg B hα _ _ _ _) hκ)]
      exact le_add_of_nonneg_right hκ.le
    · rw [Set.indicator_of_notMem ht, duration, sum_eq_zero fun z hz => spent_zero B ht hz,
        mul_zero, zero_mul]
  have h2 := integral_mono ((integrable_finsetSum _ fun z _ => hi z).const_mul (factor α a))
    ((integrable_const _).indicator hs) h1
  rw [integral_const_mul, integral_finsetSum _ fun z _ => hi z, integral_indicator hs,
    setIntegral_const, smul_eq_mul, mul_one] at h2
  exact h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity
end
