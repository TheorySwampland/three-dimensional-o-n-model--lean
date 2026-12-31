module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain

/-! A ring homomorphism that preserves moments carries each entry of the endpoint pairing to the corresponding entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print

open Network.Flow
open Network.Flow.Mark
open Network.Flow.Mark.Book (key apply_entry)
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries Matrix
open scoped Classical

variable {κ R J : Type} [Fintype κ] [CommRing R] [Algebra ℝ R]
    [CommRing J] [Algebra ℝ J] {F : Network.Flow.Frame κ}
    {L : Space R →ₗ[R] R} {U : Space J →ₗ[J] J} {φ : R →+* J}


structure Aligned (φ : R →+* J) (L : Space R →ₗ[R] R) (U : Space J →ₗ[J] J) : Prop where
  scalar : ∀ x, φ (algebraMap ℝ R x) = algebraMap ℝ J x
  moment : ∀ w, φ (Mark.moment L w) = Mark.moment U w

theorem Aligned.product (h : Aligned φ L U) {α : Type} (f : α → Leg) (w : Multiset α) :
    φ (L (w.map (token R ∘ f)).prod) = U (w.map (token J ∘ f)).prod := by
  rw [← Source.list_word,← Source.list_word]
  exact h.moment _

variable (F)

theorem Aligned.gram_map (h : Aligned φ L U) :
    φ.mapMatrix (Matrix.of (Book.entry (Mark.gram F L))) = Matrix.of (Book.entry (Mark.gram F U)) := by
  ext i j
  change φ (Book.entry (Mark.gram F L) i j) = Book.entry (Mark.gram F U) i j
  simp only [Book.entry,gram_entry,Mark.row_apply,Mark.column_apply,Mark.view_word,map_sum,map_mul,h.scalar,h.moment]

def change (φ : R →+* J) (D : Module.End R (κ → R)) : Module.End J (κ → J) :=
  (φ.mapMatrix (Matrix.of (Book.entry D))).mulVecLin

omit [Algebra ℝ R] [Algebra ℝ J] in
theorem change_entry (φ : R →+* J) (D : Module.End R (κ → R)) (i j : κ) :
    Book.entry (change φ D) i j = φ (Book.entry D i j) := by
  rw [Book.entry,change,mulVecLin_apply,mulVec_single_one]
  rfl

omit [Algebra ℝ J] in
theorem entries_apply (D : Module.End J (κ → J)) (y : κ → J) :
    Matrix.of (Book.entry D) *ᵥ y = D y := by
  funext i
  exact (apply_entry D y i).symm

omit [Algebra ℝ J] in
theorem of_product (A D : Module.End J (κ → J))
    (h : Matrix.of (Book.entry A) * Matrix.of (Book.entry D) = 1) (y : κ → J) :
    A (D y) = y := by
  rw [← entries_apply,← entries_apply D,mulVec_mulVec,h,one_mulVec]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
