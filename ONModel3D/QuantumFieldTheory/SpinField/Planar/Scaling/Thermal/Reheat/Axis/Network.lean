module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Power

/-! The joint spectrum of the thermal magnetic leg has the same energy
marginal as the axial Laplace representation. The physical network's
real windows therefore implement the thermal maximum principle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical MeasureTheory NonGaussian Set UniqueCFT.Cap
open Critical.Rotation (EnergyPoint)
open Equator.Rigid (AxialMeasure Region axialSpectrum laplace line spatial)
open Equator.Rigid.Special.Axis.Vacuum
open Equator.Rigid.Special.Axis.Crossing (InNet)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C q : ℝ} {σ : Measure EnergyPoint}

theorem energy_marginal (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (hσ : Law (spatial Q) σ) :
    σ.map Prod.fst = axialSpectrum Q := by
  apply AxialMeasure.unique _ (physical hS hg hη hc hC hQ)
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mpr
      (Harmonic.Spectrum.energy hσ.cone)
  · intro r hr
    rw [integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
    exact hσ.integrable hr
  · intro r hr
    rw [laplace, integral_map measurable_fst.aemeasurable (by fun_prop)]
    exact hσ.laplace hr

/-- The spectral upper bound in the field law's original units. -/
theorem spectrum_capped (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (hy : 0 < line Q 1)
    (hm : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    axialSpectrum Q ≤ ENNReal.ofReal (Real.exp 1 * line Q 1) •
      Equator.Rigid.Special.Axis.Spectral.weight q :=
  spectral_cap hS hg hη hc hC hQ hy hm

theorem network_power {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {G : Ground E} {R : ℝ → Motion E}
    (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (h : Law (spatial Q) σ) (hl : InNet G J) (hq : 0 < q)
    (hy : 0 < line Q 1) (hm : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ∀ r > (0 : ℝ), line Q r = line Q 1 * r ^ (-q) := by
  have hw := InNet.windows K hD hP hY hV hR hl h (spatial_radial hS hQ)
    (energy_marginal hS hg hη hc hC hQ h) hq (spectrum_capped hS hg hη hc hC hQ hy hm)
  exact magnetic_power hS hg hη hc hC hQ hq hy hm hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
