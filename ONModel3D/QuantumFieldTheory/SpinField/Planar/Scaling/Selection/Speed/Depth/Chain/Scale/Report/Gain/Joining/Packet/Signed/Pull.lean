module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! Pull the response on an event through a signed field transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Reference Meet MeasureTheory Filter Stress
open Meet.Restart.Tagged
open Meet.Restart.Tagged.Omit (transform)
open Meet.Reading
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ : ℝ}
    {φ : Group3 →* Equiv.Perm A} {W : Reader A}
    {V : Field 2 → A → ℝ} {H : Field 2 → ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : Letters A} {F : Hilbert q}

theorem Report.signed_pull (hr : Report μ W F H V)
    (U : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ g, U.site g = site g.1) (hl : ∀ g, U.letter g = φ g)
    (hμ : ConformalLaw μ Δ) (ho : SignedLaw μ) (hw : Symmetry.Almost φ μ W)
    (hH : Integrable H μ.toMeasure) (hV : ∀ b, Integrable (fun ω => V ω b) μ.toMeasure)
    (g : Group3) :
    Report μ W (U.operator g F) (H ∘ transform g) (Symmetry.pull φ g V) := by
  intro S hS x
  let T := Symmetry.turn g S
  let y := Symmetry.wordMap φ g x
  let hT := Symmetry.center g hS
  have hm := ho.transform_ae hμ g
  have hi := Symmetry.entry W hH hV T hT y
  have ht := integral_map hm.measurable.aemeasurable
    (f := fun ω => H ω * probability W T y ω + inserted W V T hT y ω)
    (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at ht
  rw [Symmetry.inner_operator U hs hl,hr _ hT]
  refine ht.trans (integral_congr_ae ?_)
  filter_upwards [hw.column g x,hw.replace V g hS x] with ω h₁ h₂
  exact congrArg₂ (· + ·) (congrArg (H (transform g ω) * ·) h₁) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
