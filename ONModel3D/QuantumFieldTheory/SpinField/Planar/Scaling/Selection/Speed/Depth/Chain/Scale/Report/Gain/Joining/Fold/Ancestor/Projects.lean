module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ancestor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Weight

/-! One exterior density works for all tests of the inner record. The remaining error is the physical reading of a centered test. -/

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

def curtain (N : ℕ) (w : Sheet N A) :=
  fun j : {j : ↥(box (4*N)) // j.val ∉ box (N/2)} => w j.val

local notation "p" => entries q (box (4*N))
local notation "W" => Shield.density univ P
local notation "V" => relative q (B.cylinders.words b r i) s x (box (4*N))

def CenteredTests (q : Letters A) (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (k N : ℕ) (δ : ℝ) (P : ↥(box N) → Sheet N A → Direction) :=
  let u := relative q U s x (box (4*N))
  ∀ d ≤ k, ∀ f : (↥(box (2*N)) → A) → ℝ, (∀ y, |f y| ≤ 1) →
    let g := fun y : Sheet N A => PowerSeries.C (f (innerSheet N y))
    |coeff d (average univ (entries q (box (4*N))) (fun y => u y *
      (g y - conditional (entries q (box (4*N))) (curtain N)
        (Shield.density univ P) g y)))| ≤ δ

theorem projects (hq : ∀ y, 0 < p y)
    (hc : CenteredTests q (B.cylinders.words b r i) s x k N δ P) :
    Projects q (B.cylinders.words b r i) s x k N δ (outside p (curtain N) V W) P := by
  intro d hd f hf
  have h : box (2*N) ⊆ box (4*N) := Critical.Cut.box_subset (by omega)
  rw [read_full B b r i s d x h hq f]
  change |(∑ y, p y * f (innerSheet N y) * coeff d (V y)) -
    ∑ y, p y * f (innerSheet N y) * coeff d (outside p (curtain N) V W y * W y)| ≤ δ
  rw [coefficient_error hq (curtain N) V W (fun y => f (innerSheet N y)) d]
  exact hc d hd f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
