module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Spherical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Layout

/-! The support readouts give the two disjoint spherical patches of the layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {a v t m n s b c : ℝ}
    {X Z : Set ℂ} {R : Portal.Rigid}

open Portal (above)

theorem Spherical.protect (h : Spherical a s t v m n X Z R) (w : Seamless M)
    (ha : Pencil.Small a)
    (hl : ∀ Q : Portal.Rigid, ∃ f : Biarc.Frame, f.base = Q (triple √(1-a^2) (-a) 0) ∧
      ∀ z : ℂ, z ∈ arc f b ↔ above a t m (-a) (Q.symm (stereo z)))
    (hr : ∀ Q : Portal.Rigid, ∃ g : Biarc.Frame, g.base = Q (triple √(1-a^2) a 0) ∧
      ∀ z : ℂ, z ∈ arc g c ↔ above a v n a (Q.symm (stereo z))) :
    Protected M a s b c X Z := by
  obtain ⟨f,hf,he⟩ := hl R
  obtain ⟨g,hg,hi⟩ := hr R
  refine ⟨_,_,apart ha.1 hf hg,f,g,patch w ha h.left_anchor h.left hf he,
    patch w ha h.right_anchor h.right hg hi,?_⟩
  intro z hz
  change ‖stereo z-f.base‖ < a^8 ∨ ‖stereo z-g.base‖ < a^8
  rw [hf,hg]
  exact h.fill z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
