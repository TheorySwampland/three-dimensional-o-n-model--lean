module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Approximation
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Lift a finite-rank smoother to the actual real Hilbert space of
the square. The lift is self-adjoint and contractive, and converges
strongly on the entire space as the averaging radii tend to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open FixedCenter.Large.Projection (Space lift inner_lift)
open scoped InnerProductSpace Topology

abbrev Plane (I : Type) [Fintype I] := Space I 2

variable {I : Type} [Fintype I]

theorem dense : DenseRange (lift (I := I) (N := 2)) :=
  ContinuousMap.toLp_denseRange ℝ (prior I) ℝ (by norm_num)

namespace Smoother

variable (S : Smoother I)

def spread (v : Plane I) : Test I :=
  ⟨fun x => ⟪v,lift (S.row x)⟫_ℝ,
    (innerSL ℝ v).continuous.comp (lift.continuous.comp S.row.continuous)⟩

theorem spread_lift (f : Test I) : S.spread (lift f) = S.smooth f := by
  ext x
  rw [S.smooth_apply]
  change ⟪lift f,lift (S.row x)⟫_ℝ = _
  rw [real_inner_comm,inner_lift]
  rfl

theorem dual (v : Plane I) (f : Test I) :
    ⟪lift (S.spread v), lift f⟫_ℝ = ⟪v,lift (S.smooth f)⟫_ℝ := by
  let T := (innerSL ℝ v).comp lift
  rw [inner_lift]
  change _ = T (∫ x, f x • S.row x ∂prior I)
  rw [← T.integral_comp_comm (S.integrable_row f)]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl)

theorem norm_smooth (f : Test I) : ‖lift (S.smooth f)‖ ≤ ‖lift f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_lift,inner_lift]
  exact S.contract f

theorem norm_spread (v : Plane I) : ‖lift (S.spread v)‖ ≤ ‖v‖ := by
  rcases (norm_nonneg (lift (S.spread v))).eq_or_lt with hz | hp
  · exact hz.ge.trans (norm_nonneg _)
  refine le_of_mul_le_mul_right ?_ hp
  rw [← sq, ← real_inner_self_eq_norm_sq,S.dual]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (S.norm_smooth _) (norm_nonneg v))

def operator : Plane I →L[ℝ] Plane I :=
  LinearMap.mkContinuous
    ({toFun := fun v => lift (S.spread v)
      map_add' := by
        intro v w
        have he : S.spread (v+w) = S.spread v + S.spread w := by
          ext x
          exact inner_add_left (𝕜 := ℝ) v w (lift (S.row x))
        rw [he,map_add]
      map_smul' := by
        intro a v
        have he : S.spread (a • v) = a • S.spread v := by
          ext x
          exact real_inner_smul_left v (lift (S.row x)) a
        rw [he,map_smul]
        rfl} : Plane I →ₗ[ℝ] Plane I)
    1 (fun v => by rw [one_mul]; exact S.norm_spread v)

theorem operator_lift (f : Test I) : S.operator (lift f) = lift (S.smooth f) :=
  congrArg lift (S.spread_lift f)

theorem norm_operator : ‖S.operator‖ ≤ 1 :=
  S.operator.opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact S.norm_spread v

theorem inner (v w : Plane I) :
    ⟪S.operator v,w⟫_ℝ = ⟪v,S.operator w⟫_ℝ := by
  refine dense.induction_on (p := fun z =>
    ⟪S.operator v,z⟫_ℝ = ⟪v,S.operator z⟫_ℝ) w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [operator_lift]
  exact S.dual v f

theorem short (v w : Plane I) : dist (S.operator v) (S.operator w) ≤ dist v w := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact S.norm_spread _

theorem strong {R : ℕ → Smoother I} (h : ∀ f : Test I,
    Tendsto (fun n => (R n).smooth f) atTop (𝓝 f)) (v : Plane I) :
    Tendsto (fun n => (R n).operator v) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨f,hf⟩ := dense.exists_dist_lt v (by positivity : (0:ℝ) < ε/3)
  have hh : Tendsto (fun n => lift ((R n).smooth f)) atTop (𝓝 (lift f)) :=
    (lift.continuous.tendsto f).comp (h f)
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/3) (by positivity)] with n hn
  refine lt_of_le_of_lt (dist_triangle _ ((R n).operator (lift f)) _)
    ((add_le_add ((R n).short _ _) (dist_triangle _ (lift f) _)).trans_lt ?_)
  rw [operator_lift,dist_comm (lift f) v]
  linarith only [hn,hf]

theorem moving {R : ℕ → Smoother I} (h : ∀ f : Test I,
    Tendsto (fun n => (R n).smooth f) atTop (𝓝 f)) {v : Plane I} {u : ℕ → Plane I}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => (R n).operator (u n)) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hu _ (half_pos hε),
    Metric.tendsto_nhds.mp (strong h v) _ (half_pos hε)] with n hn h'
  exact (dist_triangle _ ((R n).operator v) _).trans_lt
    ((add_lt_add (((R n).short _ _).trans_lt hn) h').trans_eq (add_halves ε))

end Smoother

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
