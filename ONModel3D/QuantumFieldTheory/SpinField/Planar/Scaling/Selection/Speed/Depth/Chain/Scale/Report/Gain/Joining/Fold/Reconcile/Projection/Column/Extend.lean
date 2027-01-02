module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage

/-! Restrict the inside test to the calibration box. The test norm and
its dependence set are unchanged, so the local replacement applies
to the measured law on the larger relay box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset TreeJet WordJet
open Meet.Reading (project)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {S T : Finset Site} {D U : Set Site}
    {H M E r : ℝ} {k : ℕ} {F G : (↥S → A) → Direction}
    {Y : (↥T → A) → Direction}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}

omit [Fintype A] in
theorem restrict_guard (h : S ⊆ T) (hD : D ⊆ (S : Set Site)) (hY : Guard k r D Y H) :
    ∃ Z : (↥S → A) → Direction, Guard k r D Z H ∧ Y = Z ∘ project h := by
  let a := Classical.choice (inferInstance : Nonempty A)
  let b (u : ↥S → A) (i : ↥T) := if hi : i.val ∈ S then u ⟨i.val,hi⟩ else a
  have at_point (u : ↥S → A) (i : ↥T) (hi : i.val ∈ D) : b u i = u ⟨i.val,hD hi⟩ :=
    dite_eq_left (show i.val ∈ S from hD hi)
  refine ⟨Y ∘ b,⟨hY.nonneg,?_,fun u => hY.bound (b u)⟩,?_⟩
  · intro y z he
    refine hY.region _ _ fun i hi => ?_
    rw [at_point y i hi,at_point z i hi]
    exact he ⟨i.val,hD hi⟩ hi
  funext y
  refine hY.region _ _ fun i hi => ?_
  exact (at_point (project h y) i hi).symm

theorem apply_external (hb : Baseline p s n) (hc : Consistent p s n)
    (h : S ⊆ T) (hD : D ⊆ (S : Set Site)) (hu : Disjoint U D)
    (hY : Guard k r D Y H) (hf : Pair (table hb S x) k r U F G M E) :
    testNorm k r ((table hb T x).law ((F ∘ project h)*Y) -
      (table hb T x).law ((G ∘ project h)*Y)) ≤ E * H := by
  obtain ⟨Z,hZ,he⟩ := restrict_guard h hD hY
  rw [he]
  change testNorm k r ((table hb T x).law ((F*Z) ∘ project h) -
    (table hb T x).law ((G*Z) ∘ project h)) ≤ _
  rw [Relay.table_project hb hc h,Relay.table_project hb hc h]
  exact hf.test hu hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
