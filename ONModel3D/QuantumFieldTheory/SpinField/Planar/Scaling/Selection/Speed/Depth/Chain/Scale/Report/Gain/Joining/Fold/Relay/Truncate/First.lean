module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Keep the first sensor on the actual shifted microcell and pay for all its letters by the same sparse law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate

open Filter Finset PowerSeries WordJet TreeJet
open WordJet.Shield (average)
open UniqueCFT.Report (Law)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Real (exp)
open scoped Classical Topology

variable {Ω I : Type} [Fintype Ω] [Fintype I]
    {Q : Model Ω} {p : Law Ω} {F O : Ω → Direction}
    {A B D H M δ ε σ : ℝ} {k j r n : ℕ}

open Reference
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Meet.Reading (project)

variable {Y : Type} [Fintype Y] {m N d t : ℕ} {z : Site} {K : Channel (width m) Y}
    {V : Finset Site} {μ : Model (↥(Relay.Layout.domain m j) → Y)} {a η : ℝ}

theorem sparse (h : Relay.Layout.Placed m N j d z) (hd : 8*j^2 ≤ d)
    (ht : TreeJet.Layout.budget m N ≤ t)
    (hs : StableLaw K t j k a δ η μ) :
    μ.Faithful (h.first hd Y) k a δ η := by
  let b := h.fits (h.initial_inside hd)
  have he := h.initial_card.trans ((Nat.le_add_right ..).trans (Entry.paired ht h.large))
  exact hs (Nat.zero_le _) (show Survey.Sensed K (j^t) 0 (h.first hd Y).prob from
    ⟨_,b,he,_,(Kernel.reveal id).privateLaw,rfl⟩)

def restricted (z : Site) (F : Word Y n → Direction) :=
  F ∘ crop (z := z) (W := box n) (Finset.Subset.refl (StatisticalMechanics.move z (box n)))

omit [Fintype Y] in
theorem placed (hz : StatisticalMechanics.move z (box n) ⊆ V) (F : Word Y n → Direction) :
    F ∘ crop hz = restricted z F ∘ project hz := rfl

omit [Fintype Y] in
theorem bound_restricted (ha : 0 ≤ a) (hu : a ≤ 1)
    (hH : 0 ≤ H) (F : Word Y n → Direction) (z : Site)
    (v : ↥(StatisticalMechanics.move z (box n)) → Y) :
    testNorm k a (restricted z (cut k H ∘ F) v) ≤ H :=
  (norm_scale ha hu k _).trans (cap hH _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
