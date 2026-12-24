module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Mirror
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Instance
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Variance
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Layer

/-! The currents of the time bonds in a homogeneous field. The mean square of
a finite sum is at most its contact term, and the reflections then give the
critical decay of the correlations with a constant which does not depend on
the strength of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter MeasureTheory PhaseDiagram
open FixedCenter.Large (latticeFlow latticeCost wedge contact)
open FixedCenter.Large.Spectrum (continuous_latticeFlow continuous_latticeCost)
open Twist (tableOn sum_tableOn corr)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}


/-- The current of a bond in the plane of `i` and `j`. -/
theorem current_basic (k : Fin 3) (x : Site) (σ : SpinConfiguration N) :
    current β (basicRotation i j) k x σ = β * wedge i j (σ x) (σ (x + Pi.single k 1)) := by
  simp only [current, Twist.inner_basicRotation_left, wedge]

theorem field_variance_le (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j)
    (a : FixedCenter.Large.Spectrum.Table) :
    (∫ σ, (latticeFlow β i j a σ)^2 ∂(fieldPhase β i h).toMeasure) ≤
      ∫ σ, latticeCost β i j a σ ∂(fieldPhase β i h).toMeasure := by
  classical
  refine le_of_tendsto_of_tendsto
    (tendsto_field_integral h2 hβ hh eventually_injOn_dyadic ((continuous_latticeFlow a).pow 2))
    (tendsto_field_integral h2 hβ hh eventually_injOn_dyadic (continuous_latticeCost a)) ?_
  filter_upwards [eventually_injOn_dyadic (a.support.image Prod.fst)] with m hm
  refine Twist.field_variance_le hβ.le hij hh.le fun x hx y hy hxy => ?_
  exact Prod.ext (hm (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) (Prod.ext_iff.mp hxy).1)
      (Prod.ext_iff.mp hxy).2

theorem field_currents_sq_le (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j)
    (P : Finset (Site × Fin 3)) (f : Site × Fin 3 → ℝ) :
    (∫ σ, (∑ x ∈ P, f x * current β (basicRotation i j) x.2 x.1 σ)^2
      ∂(fieldPhase β i h).toMeasure) ≤ β * ∑ x ∈ P, f x ^ 2 := by
  have h1 := field_variance_le h2 hβ hh hij (tableOn P f)
  have he (σ : SpinConfiguration N) : latticeFlow β i j (tableOn P f) σ =
      ∑ x ∈ P, f x * current β (basicRotation i j) x.2 x.1 σ := by
    refine (sum_tableOn P f (fun x s => β * s * wedge i j (σ x.1) (σ (x.1 + Pi.single x.2 1)))
      fun x => by ring).trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [current_basic]
    ring
  have hc (σ : SpinConfiguration N) : latticeCost β i j (tableOn P f) σ ≤ β * ∑ x ∈ P, f x ^ 2 := by
    refine (sum_tableOn P f (fun x s => β * s^2 * contact i j (σ x.1) (σ (x.1 + Pi.single x.2 1)))
      fun x => by ring).trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg hβ.le (sq_nonneg _))
      ((le_abs_self _).trans (FixedCenter.Large.Cylinder.contact_le hij _ _))
  simp only [he] at h1
  refine h1.trans ((integral_mono (Twist.integrable (continuous_latticeCost _))
    (integrable_const _) hc).trans_eq (by simp))

/-- The correlation of the currents of two time bonds. -/
def fieldCorr (β : ℝ) (i j : Fin N) (h : ℝ) (z : Site) : ℝ :=
  corr β (fieldPhase β i h) (fun _ => basicRotation i j) (false, (0, true)) (false, (0, true)) z

theorem isPositive_field (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j) :
    Twist.IsPositive (corr β (fieldPhase β i h) fun _ => basicRotation i j) Twist.mirror β :=
  (isMirrored_fieldPhase h2 hβ hh).isPositive hβ.le fun l P f =>
    Twist.link_sq_le_of (field_currents_sq_le h2 hβ hh hij) (Ward.basicRotation_skew i j) l.2 P f

/-- The cubic decay in time, uniformly in the field and in the lateral displacement. -/
theorem abs_fieldCorr_le (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j) (z : Site) :
    |fieldCorr β i j h z| * (1 + |(z 0 : ℝ)|)^3 ≤ 64 * Twist.IsPositive.decayConst * β := by
  have h1 := (isPositive_field h2 hβ hh hij).value_decay (0, 0) (false, (0, true))
    (false, (0, true)) z
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (abs_nonneg _)).trans h1
  rw [Twist.level, Int.cast_add, ← two_mul, abs_mul, abs_two]
  linarith only [abs_nonneg (z 0 : ℝ)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
