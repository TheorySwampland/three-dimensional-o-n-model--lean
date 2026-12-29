module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A derivative in a positive direction is nonnegative and bounded
by the transverse response at that very background. This gives the
unperturbed two-point upper bound without any full-mesh hypothesis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Filter Set
open NonGaussian (betaChi)
open Collision (Window State)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p a f g : RealTest} {Q : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem covariance_bound (ha : Window a) (hf : Window f) (hg : Window g) :
    let M := Rigid.normalizedLaw Q
    0 ≤ covariance M a f g ∧ covariance M a f g ≤ transverse M a g f ∧
      transverse M a g f ≤ transverse M 0 g f := by
  let M := Rigid.normalizedLaw Q
  have ht := (mean_deriv (cluster_regular hν hS hp hQ) ha hf hg 0).tendsto_slope_zero_right
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at ht
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t⁻¹ * (mean M (a+t • f) g - mean M a g) ∈ Icc 0 (transverse M a g f) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hh := smul_window ht.le hf
    obtain ⟨h₁,h₂,_⟩ := cluster_response hν hS hp hQ ha hh hg
    refine ⟨mul_nonneg (inv_nonneg.mpr ht.le) h₁,?_⟩
    have he := h₂.trans (cluster_anti hν hS hp hQ ha hh hg hh)
    rw [transverse_smul] at he
    exact (inv_mul_le_iff₀ ht).mpr he
  have hh := isClosed_Icc.mem_of_tendsto ht hb
  refine ⟨hh.1,hh.2,?_⟩
  simpa only [zero_add] using cluster_anti hν hS hp hQ zero_window ha hg hf

variable (h : Critical.Interaction.Scales Q Δ)

omit hν hS hp hQ in
theorem vacuum_pair {c : ℝ} (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (f g : RealTest) :
    transverse (Q.map fun ω => c • ω) 0 f g ≤ ‖valued hu f‖ * ‖valued hu g‖ := by
  rw [transverse_at_zero hu,← valued_inner hu]
  exact real_inner_le_norm ..

theorem response_bound (ha : Window a) (hf : Window f) (hg : Window g) :
    let hu := (calibrate hν hS hp hQ h).2.1
    let M := Rigid.normalizedLaw Q
    mean M (a+g) f - mean M a f ∈ Icc 0 (‖valued hu f‖ * ‖valued hu g‖) := by
  obtain ⟨hl,hm,hu⟩ := cluster_response hν hS hp hQ ha hg hf
  exact ⟨hl,hm.trans (hu.trans (vacuum_pair (calibrate hν hS hp hQ h).2.1 f g))⟩

theorem mean_bound (ha : Window a) (hf : Window f) :
    let hu := (calibrate hν hS hp hQ h).2.1
    mean (Rigid.normalizedLaw Q) a f ∈ Icc 0 (‖valued hu f‖ * ‖valued hu a‖) := by
  have he := response_bound hν hS hp hQ h zero_window hf ha
  simpa only [zero_add,mean_zero hν hS hp hQ hf,sub_zero] using he

theorem susceptibility (ha : Window a) (hf : Window f) (hg : Window g) :
    let hu := (calibrate hν hS hp hQ h).2.1
    covariance (Rigid.normalizedLaw Q) a f g ∈ Icc 0 (‖valued hu f‖ * ‖valued hu g‖) := by
  rw [covariance_comm]
  obtain ⟨hl,hm,hu⟩ := covariance_bound hν hS hp hQ ha hg hf
  exact ⟨hl,hm.trans (hu.trans (vacuum_pair (calibrate hν hS hp hQ h).2.1 f g))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
