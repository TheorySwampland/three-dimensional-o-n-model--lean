module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Device

/-! The calibrated variables and the half-space estimate come from
the same experiment. Its ceiling is independent of the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical
open Critical
variable {I X : Type} [Fintype I] [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

open Atlas (Resolution Instrument Device Space)
open Letter.Packet.Field.Plane (mirrorTest)
variable {s : Resolution} {O : Instrument s I}

theorem experiment (hd : a.d₀ ≤ d) (hp : Continuous p) (hD : 0 ≤ a.D) (ht : 0 < τ)
    (h : ∀ᶠ N in atTop, ∃ x : Sample O N, x.Fits a Q p d τ M)
    {G : Source} (hg : ∀ f, G f =ᶠ[𝓝 0] line M f) :
    Experiment Q p a.ceiling G := by
  obtain ⟨Y,⟨L,hL⟩,he⟩ := assemble hd hp h
  exact ⟨I,Atlas.Space,_,_,Sample.mesh Y,M,L,hL.le,hg,a.D,hD,τ,ht,he⟩

theorem common {J : Type*} {O : J → Instrument s I}
    {d : J → ℝ} {M : J → SpinTest 2 → ℝ} {G : J → Source}
    (hd : ∀ j, a.d₀ ≤ d j) (hp : Continuous p) (hD : 0 ≤ a.D) (ht : 0 < τ)
    (h : ∀ j, ∀ᶠ N in atTop, ∃ x : Sample (O j) N, x.Fits a Q p (d j) τ (M j))
    (hg : ∀ j f, G j f =ᶠ[𝓝 0] line (M j) f) :
    ∀ j, Experiment Q p a.ceiling (G j) :=
  fun j => experiment (hd j) hp hD ht (h j) (hg j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
