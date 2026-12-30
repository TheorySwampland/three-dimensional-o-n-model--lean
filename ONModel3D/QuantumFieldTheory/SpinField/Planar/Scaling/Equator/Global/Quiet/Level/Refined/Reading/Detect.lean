module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source

/-! Local finiteness on transverse cuts is preserved by a common
positive dilation of the three windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal Pointwise Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H} {t : ℝ}

/-- Finiteness restricted to a separated pair of small windows and
a regularized conditioning region with transverse circular cuts. -/
def Detects (M : Set ℂ → VonNeumannAlgebra H) (x : H) : Prop :=
  ∀ {d : ℝ}, 0 < d → ∀ N S T c, Transverse.Geometry N S T c d →
    chargeAt x (M N) (join (M N) (M T)) (M S) ≠ ⊤

theorem Detects.placed (h : Detects M x) (ht : 0 < t) :
    Detects (Level.placed M t) x := by
  intro d hd N S T c hw
  exact h (mul_pos ht hd) _ _ _ _ (hw.scale ht)

def Atomic (G : Ground H) (ξ : ℝ → H) : Prop :=
  Detects (planeNet G.net) G.vacuum ∧ ∀ᶠ T in atTop, Detects (planeNet G.net) (ξ T)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
