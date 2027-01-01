module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Lattice

/-! The lattice reading in the calibrated record uses the actual book,
including its chosen unit and both lists of coefficients. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Filter Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open NonGaussian
open Radial.Magnetic.Word

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (g : Template s e u y R A b j c d)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {s₀ ℓ γ : ℝ} {w J : ℕ → ℝ}
    {z : ℕ → Table.Map g.frame.Tone}

theorem Template.book_finite : FiniteDimensional ℝ (low Q g.book.base 44) :=
  inferInstanceAs (FiniteDimensional ℝ (low Q Δ 44))

attribute [local instance] Template.book_finite

set_option maxHeartbeats 1100000 in
theorem Template.records (h : Recorded hν S p R e c d A (b^j) g.frame s₀ ℓ w J γ z) :
    let l := Depth.visit ν S p Q s₀ ℓ
    let v := fun n => Contact.reading hν g.book e R (b^j) g.frame (time s₀ ℓ n)
    Layer.Records l g.frame γ (Meet.Weight.threshold w J) v z ∧
    ∀ᶠ n in l, ∀ t, g.frame.size t ≤ Meet.Weight.threshold w J n →
      |v n t| ≤ Layer.load g.frame 0 t := by
  have he (T : ℝ) : Contact.reading hν g.book e R (b^j) g.frame T =
      Tree.atTone hν e (Short.inner hν R g.frame.ends.unit Δ c)
        (Short.outer hν R g.frame.ends.unit Δ d) R T A (b^j) g.frame := by
    unfold Contact.reading
    rw [g.protect]
    rfl
  simp only [he]
  exact ⟨h.1,h.2.2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
