module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! Product-space estimates for the diagonal vacuum coefficient.
The first slot supplies all decay in the energy variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open MeasureTheory Set
open Critical.Rotation (EnergyPoint)
open NonzeroQFT (coordinateSpectralCone)
open scoped ComplexConjugate

abbrev Event := ℝ × Critical.Rotation.Plane
abbrev Sample := EnergyPoint × Event

def amplitude (X : EnergyPoint → ℂ) (w : Event → ℝ) (p : Sample) : ℂ :=
  conj (X p.1) * w p.2

def frequency (p : Sample) := p.1.1
def initial (p : Sample) := Turn.origin p.2 p.1
def odd (θ t : ℝ) (p : Sample) := Turn.slope θ t p.2 p.1
def even (θ t : ℝ) (p : Sample) := Turn.evenPart θ t p.2 p.1

theorem measurable_initial : Measurable initial := by
  apply Continuous.measurable
  unfold initial Turn.origin
  fun_prop

theorem measurable_odd (θ t : ℝ) : Measurable (odd θ t) := by
  apply Continuous.measurable
  unfold odd Turn.slope
  fun_prop

theorem measurable_even (θ t : ℝ) : Measurable (even θ t) := by
  apply Continuous.measurable
  unfold even Turn.evenPart
  fun_prop

variable {σ : Measure EnergyPoint} {X : EnergyPoint → ℂ} {w : Event → ℝ}

theorem amplitude_integrable (hx : Integrable X σ) (hw : Integrable w) :
    Integrable (amplitude X w) (σ.prod volume) := by
  have hc : Integrable (fun z => conj (X z)) σ :=
    hx.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hx.1)
      (.of_forall fun z => (Complex.norm_conj _).le)
  exact hc.mul_prod hw.ofReal

theorem amplitude_moment (k : ℕ) (hx : Integrable (fun z => z.1^k * ‖X z‖) σ)
    (hw : Integrable w) :
    Integrable (fun p => ‖amplitude X w p‖ * frequency p ^ k) (σ.prod volume) := by
  refine (hx.mul_prod hw.norm).congr (.of_forall fun p => ?_)
  dsimp only [amplitude,frequency]
  rw [norm_mul,Complex.norm_conj,Complex.norm_real]
  ac_rfl

theorem amplitude_control (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hc : HasCompactSupport w) (θ t : ℝ) :
    ∃ C : ℝ, ∀ᵐ p ∂σ.prod (volume : Measure Event),
      amplitude X w p = 0 ∨ (|odd θ t p| ≤ C * frequency p ∧ |even θ t p| ≤ C * frequency p) := by
  obtain ⟨C,hC⟩ := Turn.phase_bound θ t hc
  refine ⟨C,?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ)
    (ν := (volume : Measure Event))).ae hσ] with p hp
  by_cases hv : w p.2 = 0
  · exact Or.inl (by simp [amplitude,hv])
  exact Or.inr (hC _ (subset_tsupport _ hv) _ hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
end
