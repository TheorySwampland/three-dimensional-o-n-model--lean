module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert

/-! Represent a letter observable by its pairings with all finite
events containing the origin. The two contributions are a field
observable and one signed replacement of the origin probability.
No inverse of the observation map is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

def probability (W : Reader A) (S : Finset Site) (x : ↥S → A) (ω : Field 2) :=
  ∏ i : ↥S, (W.sensor.read ω i.val).mass (x i)

def inserted (W : Reader A) (V : Field 2 → A → ℝ)
    (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A) (ω : Field 2) :=
  V ω (x ⟨0,hs⟩) * ∏ i ∈ Finset.univ.erase (⟨0,hs⟩ : ↥S), (W.sensor.read ω i.val).mass (x i)

def blockField (Δ : ℝ) (m : ℕ) (H : Field 2 → ℝ) (ω : Field 2) :=
  ∑ d : ↥(box m), H (child Δ m ω d.val)

def Report [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : FieldLaw 2) (W : Reader A) {q : Letters A}
    (F : Hilbert q) (H : Field 2 → ℝ) (V : Field 2 → A → ℝ) : Prop :=
  ∀ (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A),
    ⟪(Hilbert.tests q).word S x,F⟫ =
      ∫ ω, H ω * probability W S x ω + inserted W V S hs x ω ∂μ.toMeasure

theorem inserted_eq (W : Reader A) (V : Field 2 → A → ℝ)
    (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A) (ω : Field 2) :
    inserted W V S hs x ω =
      (V ω (x ⟨0,hs⟩) / (W.law ω).mass (x ⟨0,hs⟩)) * probability W S x ω := by
  unfold probability inserted
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0,hs⟩ : ↥S)),origin,
    ← mul_assoc,div_mul_cancel₀ _ ((W.law ω).positive _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
