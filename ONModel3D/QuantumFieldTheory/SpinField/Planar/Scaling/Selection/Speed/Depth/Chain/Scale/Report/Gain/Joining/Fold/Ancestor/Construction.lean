module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Local

/-! Construct both parts of the moving shield on one large word table and for every bounded inner test at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Critical Reference Meet Meet.Reading
open Meet.Detection (signal)
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)

variable {A E X : Type} [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Finset Site} (B : Reading.Tests A E)
    (b : Base ℕ X (E →L[ℝ] ℝ)) (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))

open Word.Survey (Sheet innerSheet LocalDensity Projects)

variable [MeasurableSpace A] {q : Letters A}
    {k N n : ℕ} {cost δ : ℝ} {i : ℤ} {s : ℕ} {x : X}
    {P : ↥(box N) → Sheet N A → Direction}

local notation "q₀" => entries q (box (4*N))
local notation "U" => B.cylinders.words b r i

theorem obtain_density [MeasurableSingletonClass A] {M : ℝ}
    (hq : ∀ y, 0 < q₀ y) (hz : ∀ y, U (box (4*N)) y s 0 (fun _ => x) = q₀ y)
    (hp : ∀ u y, constantCoeff (P u y) = 0) (hl : Applies n P)
    (h₀ : 1 ≤ cost) (hM : M ≤ cost) (hK : allowance k N M ≤ cost)
    (hV : ∀ d ≤ k, ∑ y, q₀ y *
      (1+|U (box (4*N)) y s d (fun _ => x) / q₀ y|)^(2*(k*4)) ≤ M)
    (hP : ∀ u, ∑ y, q₀ y * (1+testNorm k 1 (P u y))^(exponent k) ≤ M)
    (hc : CenteredTests q U s x k N δ P) :
    ∃ W, LocalDensity q k N n cost W P ∧ Projects q U s x k N δ W P := by
  have hv := relative_one U s x hq hz
  refine ⟨_,local_density hq hv hp hl h₀ hM hK ?_ hP,projects B b r hq hc⟩
  simpa only [relative_coeff] using hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
