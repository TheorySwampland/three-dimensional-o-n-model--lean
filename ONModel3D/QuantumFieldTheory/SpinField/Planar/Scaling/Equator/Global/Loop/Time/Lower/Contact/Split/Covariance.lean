module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Bracket
public import UniqueCFT.Entropy.Notch.Seam

/-! Finite covariance tests and localization of the full planar commutant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Filter Set Matrix UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open Light.Lift (expect)
open scoped Kronecker Matrix.Norms.L2Operator

/-- The finite joint reading of any two contractions is close to the product of its marginals. -/
def CovBound (l : Filter Light.Index) (P Q : Light.Patch) (ε : ℝ) : Prop :=
  ∀ᶠ i in l, ∀ (X : Matrix (P.space i) (P.space i) ℂ)
    (Y : Matrix ((P.remove Q).space i) ((P.remove Q).space i) ℂ), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖expect (P.joint Q i) (X ⊗ₖ Y) - expect (Mutual.product (P.joint Q i)) (X ⊗ₖ Y)‖ ≤ ε

theorem CovBound.filter_mono {l m : Filter Light.Index} {P Q : Light.Patch} {ε : ℝ}
    (h : CovBound l P Q ε) (hm : m ≤ l) : CovBound m P Q ε :=
  Filter.Eventually.filter_mono hm h

/-- The empty compact set in exterior duality makes the global commutant local in every nonempty open window. -/
theorem commutant_le_open {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H} (h : Notch.Outer M)
    {A : Set ℂ} (ho : IsOpen A) (hne : A.Nonempty) :
    (M univ).commutant ≤ M A := by
  simpa only [closure_empty,compl_empty] using h
    (A := (∅ : Set ℂ)) Bornology.isBounded_empty ho hne (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
