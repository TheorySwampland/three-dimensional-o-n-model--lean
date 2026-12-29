module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Route

/-! A finite-energy mode is realized by a lower point. The cost may
depend on the chosen accuracy, and the predicate can restrict the
point family to specified representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber level)
open Detection.Mixing (borel)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Delete.Exterior (Motion)
open Stiffness.Markov (lower)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {d q : ι → ℕ} {A : (ι → Reading) → Prop}
    {P : Fiber} [CompleteSpace P.E] {C : PhysicalFrame P l} {S : Motion P} {t : ℝ} {Z : ι → Reading}

def PointMode (C : PhysicalFrame P l) (S : Motion P) (t : ℝ) (d q : ι → ℕ)
    (A : (ι → Reading) → Prop) : Prop :=
  ∀ e, ∀ x ∈ level P.heat e, ∀ δ > (0:ℝ), ∃ Y : ι → Reading,
    A Y ∧ Paid l q Y ∧ ∀ᶠ i in l,
      dist (borel (d i) (Y i)) (C.lift i (S.terminal (2*t) x)) < δ

def LowerPoint (l : Filter ι) (d q : ι → ℕ) (A : (ι → Reading) → Prop) (Z : ι → Reading) :=
  ∃ Y : ι → Reading, A Y ∧ Paid l q Y ∧ Z = fun i => behind (d i) (Y i)

theorem PointMode.modes (h : PointMode C S t d q A) :
    Modes C S t (LowerPoint l d q A) := by
  intro e x hx δ hδ
  obtain ⟨Y,hy,hp,ht⟩ := h e x hx δ hδ
  refine ⟨_,fun i => borel (d i) (Y i),⟨Y,hy,hp,rfl⟩,?_⟩
  obtain ⟨_,_,hp'⟩ := hp
  filter_upwards [hp',ht] with i hi hj
  exact ⟨behind_ae hi.1 _,hj⟩

theorem LowerPoint.localize (h : LowerPoint l d q A Z) (hd : ∀ᶠ i in l, q i ≤ d i) :
    ∀ᶠ i in l, (∃ B, TestBound (Z i) B) ∧ DependsOn (Z i) (lower 2 0) := by
  obtain ⟨Y,_,⟨_,_,hy⟩,rfl⟩ := h
  filter_upwards [hy,hd] with i hi hj
  obtain ⟨hm,B,hB⟩ := behind_bounded hi.1 (d i)
  refine ⟨⟨B,hm,hB⟩,(behind_local hi.2.1 (d i)).mono ?_⟩
  intro z hz
  change z 2 ≤ (q i:ℤ)-d i at hz
  change z 2 ≤ 0
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
