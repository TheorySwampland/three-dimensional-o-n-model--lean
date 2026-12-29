module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Power

/-! Locality of the trace leg in the physical network supplies the
test vectors at every origin. The spectral comparison follows from
the joint mass law of the same leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical MeasureTheory Set UniqueCFT.Cap
open Critical.Rotation (EnergyPoint)
open Equator.Rigid (Region)
open Equator.Rigid.Special.Axis.Vacuum (network)
open Equator.Rigid.Special.Axis.Crossing (InNet)
open Equator.Law.Trace (quintic_of_laplace)
open NonGaussian.Harmonic.Spectrum (Law)
open NonGaussian.Harmonic.Pair (axisPoint)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector

variable {P Q : FieldLaw 2} {A : FieldLaw 2 → ℝ} {σ : Measure EnergyPoint}
    {G : ℝ → ℝ} {η C : ℝ}

theorem window {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {H : Ground E} {R : ℝ → Motion E}
    (K : Kinematics H) (hD : Sector.DiskLaw H)
    (hP : UniqueCFT.Entropy.Pulse.Propagates H.net)
    (hY : UniqueCFT.Entropy.Sector.Rays H)
    (hV : ∀ θ, R θ H.vacuum = H.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (H.net.alg V) = H.net.alg (rotate θ '' V))
    (h : Law (kernel A Q) σ) (hl : InNet H J)
    (hm : ∀ s, A (action s Q) ≤ C) :
    Nonempty (TraceWindow A Q (fun _ => network H)) := by
  obtain ⟨d,hd,he⟩ := marginal h (radial A Q) (decay h hm)
  have hi (r : ℝ) (hr : 0 < r) :
      Integrable (fun x => Real.exp (-(r*x))) (Equator.Law.Trace.energy d) := by
    rw [← he,integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
    exact h.integrable hr
  have hv (r : ℝ) (hr : 0 < r) :
      (∫ x, Real.exp (-(r*x)) ∂Equator.Law.Trace.energy d) = (r^6)⁻¹ * A (action (Real.log r) Q) := by
    rw [← he,integral_map measurable_fst.aemeasurable (by fun_prop)]
    exact (h.laplace hr).trans (axis hr.le)
  have hb := (quintic_of_laplace hd hm hi hv).trans_eq (sixth _)
  exact ⟨⟨d,_,hd,hi,hv,InNet.windows K hD hP hY hV hR hl h (radial A Q) he
    (by norm_num : (0:ℝ) < 6) hb⟩⟩

theorem at_zero (h : Law (kernel A Q) σ) (ho : Orbit P G η)
    (hQ : Q ∈ Infrared.cluster P G) (hz : A Q = 0) :
    ∀ t : ℝ, 0 < t → kernel A Q (axisPoint t) = 0 := by
  intro t ht
  rw [← h.laplace ht,(zero_iff h ho hQ).mp hz,integral_zero_measure]

theorem zero_orbit (h : Law (kernel A Q) σ) (ho : Orbit P G η)
    (hQ : Q ∈ Infrared.cluster P G) (hz : A Q = 0) (s : ℝ) :
    A (action s Q) = 0 := by
  have hzero := at_zero h ho hQ hz _ (Real.exp_pos s)
  rw [axis (Real.exp_pos _).le,Real.log_exp] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
