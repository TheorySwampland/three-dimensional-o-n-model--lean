module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Progress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Begin with a normalized input revealed on the initial box, with no prediction error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {l : ℕ} {H K H' K' δ : ℝ} {f : P.I → Direction}

theorem Panel.presented (S : System (↥V → A) κ) (d : Fee κ) (m : ℕ)
    (hp : Located P.kernel P.region)
    (hf : ∀ i, testNorm d.k d.r (f i) ≤ d.B^m) :
    P.Tracked S d m (report P.kernel f) f := by
  have hb := d.scale
  have he := d.small
  exact ⟨(Pair.refl (hp.guard f (by positivity) hf)).mono (Set.Subset.refl _)
    le_rfl (by positivity),hf⟩

theorem Panel.initial (S : System (↥V → A) κ) (d : Fee κ) (m : ℕ)
    (hp : Located P.kernel P.region) (hx : X = report P.kernel f)
    (hf : ∀ i, testNorm d.k d.r (f i) ≤ d.B^m) :
    P.Tracked S d m X f ∧ P.charge.mass d.k d.r f ≤ d.B^m :=
  ⟨hx.symm ▸ Panel.presented S d m hp hf,P.charge.mean_bound hf⟩

theorem located_projection {U T : Finset Site} (ht : U ⊆ T) :
    Located (A := A) (Kernel.reveal (Meet.Reading.project ht)) (U : Set Site) := by
  intro x y he
  have h : Meet.Reading.project ht x = Meet.Reading.project ht y :=
    funext fun i => he ⟨i,ht i.property⟩ i.property
  funext i
  simp only [Kernel.reveal,h]
  split <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
