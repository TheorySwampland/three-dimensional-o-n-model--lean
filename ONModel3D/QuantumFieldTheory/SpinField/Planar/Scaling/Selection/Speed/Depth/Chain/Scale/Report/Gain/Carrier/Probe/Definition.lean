module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Shift

/-! A probe pairs a finite word with the change of the local potential
under two choices of the root letter. The definition does not require a
numerical lower bound on the letter probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe

open Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical RealInnerProductSpace

def Index (A : Type) := (Σ S : Finset Site, (↥S → A)) × A × A

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

/-- The part of a vector on configurations whose root letter is a. -/
def slice (p : Letters A) (a : A) : Hilbert p →L[ℝ] Hilbert p :=
  LocalTest.restrict p {0} fun _ => a

/-- The exterior vector agreeing with F when the root is a. -/
def replace (a : A) (F : Hilbert p) : Hilbert p :=
  if h : ∃ G : Hilbert p, LocalTest.condition p 0 G = G ∧ slice p a G = slice p a F
  then h.choose else 0

/-- The sum of all translated layers touching the root box. -/
def root (hh : Homogeneous p) (f : ∀ r, Word A r → ℝ) : Hilbert p :=
  ∑' r : ℕ, touch hh f 0 r

def read (hh : Homogeneous p) (j : Index A) (f : ∀ r, Word A r → ℝ) : ℝ :=
  ⟪(Hilbert.tests p).word j.1.1 j.1.2, replace j.2.1 (root hh f) - replace j.2.2 (root hh f)⟫

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe
end
