module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Twist
public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Result

/-! After character projection the twisted observable is invariant under rotations of both layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity

open MeasureTheory Facing Stationary Filter
open Vacuum (turn)
open Copy (combined)
open Direction (north layerMean)
open Cylinder.Frame (normal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal ComplexConjugate Topology

variable {N L d : ℕ+} {β ρ : ℝ} {m r : ℕ}

variable {R : Action N d}

def test (β : ℝ) (R : Action N d) (r : ℕ) (y : Square L) (g : GroupO N)
    (p : Layer N L × Layer N L) : ℂ :=
  conj (LinearMap.trace ℂ _ (R g)) * (integrand β r y g p : ℂ)

theorem continuous_test (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L) :
    Continuous (Function.uncurry (test β R r y)) := by
  have hc : Continuous fun g => LinearMap.trace ℂ _ (R g) :=
    Character.continuous_trace hR.2.1
  exact (Complex.continuous_conj.comp (hc.comp continuous_fst)).mul
    (Complex.continuous_ofReal.comp (continuous_integrand N β r y))

theorem turn_combined (k g : GroupO N) (y : Square L) (t : Layer N L) :
    combined (k * g * k⁻¹) y (turn L k t) = turn L k (combined g y t) := by
  rw [Copy.combined_apply, Copy.combined_apply, ← Spectral.turn_mul,
    show (k * g * k⁻¹)⁻¹ * k = k * g⁻¹ by group, Spectral.turn_mul, Copy.translate_turn]

theorem trace_conjugation (R : Action N d) (k g : GroupO N) :
    LinearMap.trace ℂ _ (R (k * g * k⁻¹)) = LinearMap.trace ℂ _ (R g) := by
  rw [map_mul R, map_mul R, LinearMap.trace_mul_cycle ℂ _ _ (R k⁻¹),
    ← map_mul R, inv_mul_cancel, map_one R, one_mul]

def averaged (β : ℝ) (R : Action N d) (r : ℕ) (y : Square L) (p : Layer N L × Layer N L) :=
  ∫ g, test β R r y g p ∂haar (GroupO N)

theorem continuous_averaged (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L) :
    Continuous (averaged β R r y) := by
  have hc : Continuous (Function.uncurry (Function.swap (test β R r y))) :=
    (continuous_test β hR r y).comp continuous_swap
  unfold averaged
  simpa only [Measure.restrict_univ, Function.swap] using
    continuous_parametric_integral_of_continuous (μ := haar (GroupO N)) hc isCompact_univ

theorem averaged_turn (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L)
    (k : GroupO N) (s t : Layer N L) :
    averaged β R r y (turn L k s,turn L k t) = averaged β R r y (s,t) := by
  let F := fun g => test β R r y g (turn L k s,turn L k t)
  have hm : Continuous F := (continuous_test β hR r y).comp
    (continuous_id.prodMk continuous_const)
  have he := Character.conjugation (GroupO N) k
  change (∫ g, F g ∂haar (GroupO N)) = _
  conv_lhs => rw [← he.map_eq, integral_map he.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only [F, test, integrand]
  rw [trace_conjugation, U_turn, turn_combined, U_turn]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity
end
