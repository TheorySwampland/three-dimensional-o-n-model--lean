module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Contact
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The discrepancy in the probe variance can only be a diagonal
trace. Its coefficient is tested on contracting copies of the same
probe. A subvolume variance bound kills the coefficient exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Selection.Observation (variance discrepancy discrepancy_trace probe_square_ne_zero)
open Scaling.Dilation (probe mesh)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ}

private theorem scaled_trace (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (r s : Spacing) :
    s.val ^ 3 * discrepancy Q Δ (probe s f) r = discrepancy Q Δ f r := by
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  have he := discrepancy_trace hν hS hf hQ (Equator.Law.read_dilation hm.1 hk h) (probe s f) r
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hi : (∫ x, probe s f x ^ 2) = (s.val ^ 3)⁻¹ * (∫ x, f x ^ 2) := by
    simpa only [smul_eq_mul,hd] using!
      Measure.integral_comp_smul_of_nonneg volume (fun x => f x ^ 2) s.val (hR := s.property.le)
  apply mul_left_cancel₀ (probe_square_ne_zero hf)
  rw [mul_left_comm,he,hi,← mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero 3 s.property.ne')]

private theorem contract (r s : Spacing) (f : RealTest) :
    probe r (probe s f) = probe (mesh r s) f := by
  apply SchwartzMap.ext
  intro x
  change f (s.val • r.val • x) = f ((r.val * s.val) • x)
  rw [smul_smul,mul_comm]

theorem scales_of_decay (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (hv : ∀ s : ℕ → Spacing, Tendsto (fun i => (s i).val) atTop atTop →
      Tendsto (fun i => (s i).val ^ 3 * variance Q (probe (s i) f)) atTop (𝓝 0)) :
    Scales Q Δ := by
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  refine Equator.Law.scales_of_separated hν hS hf hQ ?_ (Equator.Law.read_dilation hm.1 hk h)
  intro r
  let s (n : ℕ) : Spacing := ⟨(n:ℝ)+1,show 0 < (n:ℝ)+1 by positivity⟩
  have hs : Tendsto (fun i => (s i).val) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ht (i : ℕ) := scaled_trace h hν hS hf hQ r (s i)
  have hz := ((hv (fun i => mesh r (s i)) (hs.const_mul_atTop r.property)).div_const
    (r.val^3)).sub ((hv s hs).const_mul ((r.val ^ (Δ-3))^2))
  rw [zero_div,mul_zero,sub_zero] at hz
  have he : discrepancy Q Δ f r = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (hz.congr fun i => ?_)
    rw [← ht i,discrepancy,contract]
    simp only [mesh,mul_pow]
    have hp : 0 < r.val := r.property
    field_simp
  have hu : variance Q f = 1 := by
    simpa only [variance,FirstZero.Ball.RealWord,mixedMoment,Fin.prod_const] using!
      (cluster_unit hν hS hf hQ).2
  rw [discrepancy,hu,mul_one,sub_eq_zero] at he
  simpa only [variance,FirstZero.Ball.RealWord,mixedMoment,Fin.prod_const] using! he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous
