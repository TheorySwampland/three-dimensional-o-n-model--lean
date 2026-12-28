module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-!
# Propagation of one magnetic pair

The normalized state of an antisymmetric pair follows the radial dilation
with total weight two, and stays bounded as the pair contracts.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Current.SpinOne (spinState spinState_bound)
open Stress.Multiple.Expansion (Propagates)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B q r t s : ℝ} {v : Point 2} {G : ScalarStressKernel 2 (Fin 2)}

theorem spinState_flow (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (B : ℝ)
    (hs : UnitRadius s) (ht : 0 < t) (ht' : t < 1) (hv : radius v = 1) :
    spinState G Δ B (s * t) v = s ^ (-2 : ℝ) • flow G Δ s (spinState G Δ B t v) := by
  have hg : Good ![-(t • v), t • v] := by
    have hr : radius (t • v) = t := by rw [radius_smul ht.le, hv, mul_one]
    have hne : t • v ≠ 0 := by
      intro h
      rw [h] at hr
      simp [radius] at hr
      exact ht.ne hr
    refine ⟨?_, fun k => ?_, fun k => ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [neg_eq_self, self_eq_neg]
    · fin_cases k
      · exact neg_ne_zero.mpr hne
      · exact hne
    · fin_cases k
      · change radius (-(t • v)) < 1
        rwa [radius_neg, hr]
      · change radius (t • v) < 1
        rwa [hr]
  have hp : s • ![-(t • v), t • v] = ![-((s * t) • v), (s * t) • v] := by
    funext k
    fin_cases k <;> simp [smul_smul]
  have he : energy Δ 2 s = s ^ (2 * Δ) := by
    rw [energy_eq Δ 2 hs.1]
    norm_num
  have hw : s ^ (-2 : ℝ) * ((2 * t) ^ (2 * Δ - 2) * s ^ (2 * Δ)) = (2 * (s * t)) ^ (2 * Δ - 2) := by
    rw [mul_left_comm (2:ℝ) s t, Real.mul_rpow hs.1.le (by positivity), mul_left_comm,
      ← Real.rpow_add hs.1, mul_comm]
    congr 2
    ring
  rw [spinState, spinState, map_smul, map_sub, flow_state hc hb hs _ hg, flow_state hc hb hs _ hg,
    hp, he, ← smul_sub, smul_smul, smul_smul, ← hw]
  congr 1
  ring

theorem spinState_propagates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hqr : q * r < 1) (hv : radius v = 1) :
    Propagates (magneticExtension K) Δ 2 r
      (fun t => spinState (magneticExtension K) Δ B (q * t) v) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  refine ⟨hr, fun t ht => ?_, ?_⟩
  · rw [mul_left_comm]
    exact spinState_flow hc hb B ht (mul_pos hq hr) hqr hv
  · obtain ⟨C, hC⟩ := spinState_bound hν hS h B
    refine ⟨C, ?_⟩
    have he : Filter.Tendsto (fun t : ℝ => q * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h₀ : Filter.Tendsto (fun t : ℝ => q * t) (nhds 0) (nhds (q * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h₀
      exact h₀.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      he.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with t ht ht'
    exact hC _ (mul_pos hq ht) ht' v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
