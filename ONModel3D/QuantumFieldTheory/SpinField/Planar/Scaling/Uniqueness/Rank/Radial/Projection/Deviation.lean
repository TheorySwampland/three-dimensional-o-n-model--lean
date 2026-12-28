module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Observation

/-!
# The heat residual from three finite scalar readings

At each mesh use the same list of preparations for the Gram matrix
and its two heat translates. The square root is continuous even if the
limiting vector lies exactly in the cubic eigenspace.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Stress.Insertion.Radial (Raw Word lin energy)
open Stress (magneticExtension)
open Critical.Interaction
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line)
open QFTInfra.Foundation

variable {R : SiteWord → ℝ}

def deviation {I : Type*} (A : Fin 3 → I → I → ℝ) (i : I) : ℝ :=
  Real.sqrt (A 2 i i - 2 * Real.exp (-3) * A 1 i i + Real.exp (-3)^2 * A 0 i i)

theorem continuous_deviation {I : Type*} (i : I) :
    Continuous (fun A : Fin 3 → I → I → ℝ => deviation A i) := by
  unfold deviation
  fun_prop

theorem deviation_eq {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : V →L[ℝ] V} (ht : T.toLinearMap.IsSymmetric) (v : I → V) (i : I) :
    deviation (fun n a b => ⟪(T ^ n.val) (v a),v b⟫_ℝ) i =
      ‖T (v i) - Real.exp (-3) • v i‖ := by
  change Real.sqrt (⟪(T^2) (v i),v i⟫_ℝ - 2 * Real.exp (-3) * ⟪(T^1) (v i),v i⟫_ℝ +
    Real.exp (-3)^2 * ⟪(T^0) (v i),v i⟫_ℝ) = _
  have he : ⟪T (T (v i)),v i⟫_ℝ = ⟪T (v i),T (v i)⟫_ℝ := ht _ _
  rw [pow_two,mul_apply_eq_comp,pow_one,pow_zero,one_apply_eq_self,he]
  refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq (norm_nonneg _))
  rw [norm_sub_sq_real,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),real_inner_smul_right]
  ring

include hν hS hp in
theorem deviation_limit (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (s : Finset Row) (u : ↥s) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val)) :
    Tendsto (fun j => deviation (observation s (fun w => grid ν S p (a j) w)) u)
      atTop (𝓝 ‖step d x (combine (template d x) u.val) -
        Real.exp (-3) • combine (template d x) u.val‖) := by
  have h := (continuous_deviation u).continuousAt.tendsto.comp
    (observation_limit hν hS hp d x s ha hl)
  rw [deviation_eq (heat d hν hp hb ht x).symmetric
    (fun v : ↥s => combine (template d x) v.val) u] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
