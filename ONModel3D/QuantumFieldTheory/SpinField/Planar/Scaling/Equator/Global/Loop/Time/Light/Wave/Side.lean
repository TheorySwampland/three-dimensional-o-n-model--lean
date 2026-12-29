module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch

/-! A lifted operator acts on precisely its own labels, independently
of the other patch used for the joint density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Filter Matrix
open scoped Matrix.Norms.L2Operator

theorem Chart.lift_conj {ι : Type*} {U : Ultrafilter ι} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, InnerProductSpace ℂ (F i)]
    [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (c : Chart U E F) (X : Ultra.operators E) {i : ι} (hi : c.good i) :
    (c.lift X).val i = (c.iso i hi).conjStarAlgEquiv (X.val i) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (c.iso i hi).surjective v
  rw [c.lift_apply X hi, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

def On (U : Ultrafilter Index) (P : Patch) (X : Ultra.operators Layer) : Prop :=
  ∀ᶠ p : Index in U, ∃ hs : P.bits p ⊆ Patch.total p,
    ∃ x : Matrix (P.space p) (P.space p) ℂ, X.val p = onRegion hs x

variable {U : Ultrafilter Index} (A B : Patch)
    (h : ∀ᶠ p : Index in U, A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Plane.layer p.2.1)
    {L : ℝ} {p : Index}

theorem lift_west (X : ∀ i, Matrix (A.space i) (A.space i) ℂ) (hX : ∀ i, ‖X i‖ ≤ L)
    (hp : A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Plane.layer p.2.1) (hs : A.bits p ⊆ Patch.total p) :
    ((coords A B h).lift (westSeq (A.remove B).space (A.extra B) X hX)).val p =
      onRegion hs (X p) := by
  rw [Chart.lift_conj _ _ hp]
  exact permute_west (A.disjoint_bits B p) (A.fits B hp) hs (X p)

theorem lift_east (Y : ∀ i, Matrix ((A.remove B).space i) ((A.remove B).space i) ℂ)
    (hY : ∀ i, ‖Y i‖ ≤ L)
    (hp : A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Plane.layer p.2.1)
    (hs : (A.remove B).bits p ⊆ Patch.total p) :
    ((coords A B h).lift (eastSeq A.space (A.extra B) Y hY)).val p =
      onRegion hs (Y p) := by
  rw [Chart.lift_conj _ _ hp]
  exact permute_east (A.disjoint_bits B p) (A.fits B hp) hs (Y p)

theorem on_west (X : ∀ i, Matrix (A.space i) (A.space i) ℂ) (hX : ∀ i, ‖X i‖ ≤ L) :
    On U A ((coords A B h).lift (westSeq (A.remove B).space (A.extra B) X hX)) := by
  filter_upwards [h] with p hp
  exact ⟨Finset.subset_union_left.trans (A.fits B hp), X p, lift_west A B h X hX hp _⟩

theorem on_east (Y : ∀ i, Matrix ((A.remove B).space i) ((A.remove B).space i) ℂ)
    (hY : ∀ i, ‖Y i‖ ≤ L) :
    On U (A.remove B) ((coords A B h).lift (eastSeq A.space (A.extra B) Y hY)) := by
  filter_upwards [h] with p hp
  exact ⟨Finset.subset_union_right.trans (A.fits B hp), Y p, lift_east A B h Y hY hp _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
