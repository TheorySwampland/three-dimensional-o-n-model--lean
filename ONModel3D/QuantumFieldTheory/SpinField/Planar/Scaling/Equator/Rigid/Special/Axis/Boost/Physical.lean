module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Moment

/-! The scalar boost matrix element fixes all wedge readings and
constant cut domains for the original spacetime smearing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open MeasureTheory NonzeroQFT Vacuum
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {x : E} {T e : ℝ}
    {σ : Measure EnergyPoint} {X : EnergyPoint → ℂ} {w : Event → ℝ}

def coefficient (σ : Measure EnergyPoint) (X : EnergyPoint → ℂ) (w : Event → ℝ)
    (t θ s : ℝ) : ℂ :=
  ∫ p : Sample, amplitude X w p * wave (Turn.phase θ t s p.2 p.1) ∂σ.prod volume

theorem physical (K : Kinematics G) (H : Shift G)
    (hT : 0 < T) (hl : x ∈ network G (cone (vertical T)))
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hx : Integrable X σ) (hx' : ∀ k : ℕ, Integrable (fun z => z.1^k * ‖X z‖) σ)
    (hw : Integrable w) (hc : HasCompactSupport w)
    (hf : Integrable (tangent (amplitude X w) initial frequency) (σ.prod volume))
    (he : (∫ p, tangent (amplitude X w) initial frequency p ∂σ.prod volume) = (e:ℂ))
    (hb : ∀ t > (0:ℝ), ∀ θ s, diagonal G.vacuum (G.net.alg (wedge t 0 θ)) x s =
      coefficient σ X w t θ s) :
    Constants (network G) x ∧ Supports (network G) x T e := by
  apply Vacuum.supports K H hT hl hs
  intro t ht
  have hA := amplitude_integrable hx hw
  have hu (θ : ℝ) := integrable_phase hσ hx hx' hw hc θ t
  have hi (θ : ℝ) := tangent_integrable hA measurable_initial (measurable_odd θ t) (hu θ).1
  obtain ⟨b,c,hbc⟩ := harmonics hf hi he
  refine ⟨b,c,fun θ => ⟨_,?_,hbc θ⟩⟩
  refine expansion hA measurable_initial (measurable_odd θ t) (measurable_even θ t)
    (hu θ).1 (hu θ).2 ?_
  intro s
  rw [hb t ht θ,coefficient]
  apply integral_congr_ae
  exact .of_forall fun p => by simp only [Turn.phase_eq,initial,odd,even]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
end
