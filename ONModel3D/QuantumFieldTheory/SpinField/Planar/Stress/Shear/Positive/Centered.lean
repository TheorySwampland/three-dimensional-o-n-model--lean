module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Vacuum

/-! Removing the vacuum vector makes a normalized magnetic diameter
little-o of its radius. This is the amount needed when an even
translation of the exterior probes contributes two more powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


abbrev vacuum (K : Kernel 2) (Δ : ℝ) : Magnetic K Δ :=
  vector (magneticExtension K) Δ emptyWord

def centered (K : Kernel 2) (Δ h : ℝ) (u : Direction) : Magnetic K Δ :=
  shellState (magneticExtension K) Δ h u.val - shellMean Δ • vacuum K Δ

theorem inner_vacuum (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hu : UnitTwoPoint K Δ) (hh : 0 < h) (h1 : h < 1) (u : Direction) :
    ⟪shellState (magneticExtension K) Δ h u.val, vacuum K Δ⟫ = shellMean Δ := by
  rw [shellState, sum_inner]
  have he := shell_response hc (fun n l x _ => congrFun (magneticExtension_spin K n l) x)
    hu hh h1 u
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, state, dite_eq_left (endpoints_good hh h1 u.val u.property),
    vacuum, inner_vector hc]
  rfl

theorem centered_norm_sq (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ)
    (hh : 0 < h) (h1 : h < 1) (u : Direction) :
    ‖centered K Δ h u‖ ^ 2 = shellExcess K Δ h u.val := by
  have hv : ⟪vacuum K Δ, vacuum K Δ⟫ = 1 := by
    rw [vacuum, inner_vector hc, pairing_empty (fun n l x _ => congrFun (magneticExtension_spin K n l) x)]
    exact h0
  have hw := (Inversion.realizable hc hh h1).2.2.2
  rw [centered, norm_sub_sq_real, real_inner_smul_right, inner_vacuum hc hu hh h1,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hw u u,
    real_inner_smul_left, real_inner_smul_right, hv, shellExcess]
  ring

theorem centered_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (u : Direction) :
    Tendsto (fun t => ‖centered K Δ t u‖ / t) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 4 * Δ - 2 := by linarith only [h.lower]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr := (ht.rpow_const (p := 4 * Δ - 2) (Or.inr hp.le)).const_mul
    (8 * (2 : ℝ) ^ (4 * Δ))
  rw [Real.zero_rpow hp.ne', mul_zero] at hr
  have hlim : Tendsto (fun t => (‖centered K Δ t u‖ / t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hr
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht'
    have hc := magneticExtension_conformal hν hS h
    rw [div_pow, centered_norm_sq hc (Inversion.empty_kernel h.moments) h.normalization
      ht'.1 (by linarith [ht'.2]), Real.rpow_sub ht'.1, Real.rpow_two, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (shell_bound hν hS h ht'.1 ht'.2.le u).2 (sq_nonneg t)
  have hs := hlim.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hs
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
