module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time.Laplace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Pulses
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band

/-! A localized one-form in the physical spacetime gives a degree-eight axial reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time

open MeasureTheory Set Filter
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence.Radial (Form Shifts Plane primitive)
open Equator.Rigid.Special.Axis.Probe (Clock)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped Topology InnerProductSpace

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}

open Critical QFTInfra.Foundation
open Equator.Rigid.Special.Axis.Divergence
open UniqueCFT.Modular.Inclusion (Ground)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {G : Ground E} {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D : ℝ}

/-- Localization is requested only for the scalar spectrum underlying the given one-form. -/
def Local (G : Ground E) (w : Fin 3 → ℝ × Plane → E) : Prop :=
  ∀ (σ : Measure EnergyPoint) (hσ : Law (Radial.kernel w) σ) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E),
    (∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2)) →
    ∀ c : ℝ, σ.map Prod.fst ≤ ENNReal.ofReal c • Spectral.weight 6 → Divergence.InNet G J

theorem reading (L : Spacetime G) (h : Bounds B F D)
    (hC : Clock C G.vacuum) (hV : Shifts C V) (hw : Form C V w) (hs : Radial.Spherical w)
    (hn : ∀ s > (0:ℝ), ‖w 0 (s,0)‖ = ‖h.vector s‖) (hl : Local G w) : Reading h := by
  obtain ⟨σ,hσ,J,hJ⟩ := Radial.exists_spectrum hw hC hV hs
  have hb (s : ℝ) (hs : 0 < s) : ‖w 0 (s,0)‖ ≤ D/s^4 := by
    rw [hn s hs,div_eq_mul_inv]
    exact h.bound s hs
  obtain ⟨_,_,⟨c,hcap⟩,_⟩ := Radial.spectrum_caps hb hσ
  have hnet := hl σ hσ J hJ c hcap
  have hcap' := column_cap hcap
  have hwin := windows L.kinematics L.disk L.pulse L.rays L.vacuum L.covariance hnet hσ
    Radial.kernel_radial (by norm_num : (0:ℝ) < 6) hcap (by norm_num : (0:ℝ) < 8) hcap'
  refine ⟨E,_,_,_,_,_,_,c,hcap',hwin,fun s => ?_⟩
  have hm : Measurable (fun x : ℝ => Real.exp (-(2*Real.exp s*x))) := by fun_prop
  rw [Poisson.target,mul_one,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_column]
  change Real.exp (8*s) * (∫ z, z.1^2 * Real.exp (-(2*Real.exp s*z.1)) ∂σ) = _
  rw [time_laplace hw hC hV hσ J hJ (Real.exp_pos s),hn _ (Real.exp_pos s)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time
end
