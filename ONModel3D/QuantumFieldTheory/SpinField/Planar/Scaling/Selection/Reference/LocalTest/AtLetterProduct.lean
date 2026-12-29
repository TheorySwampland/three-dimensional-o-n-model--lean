module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetterMask

/-! The normalized conditional replacement really evaluates the requested letter. It is multiplicative on regular tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)

theorem atLetter_condition (f : regular hk) :
    times (eliminate e i (flag {i} x ⟨_,regular_one e⟩)) (atLetter e i x f) =
      eliminate e i (flag {i} x f) := by
  let Y := reverse e (undoLetter e i x)
  let p := eliminate e i (flag {i} x ⟨_,regular_one e⟩)
  have hp : eliminate e i p = p := eliminate_idem _ _ _
  have he : flag {i} x (times p Y) = flag {i} x ⟨_,regular_one e⟩ := by
    apply restricted_ext e
    rw [← multiply_cut,← eliminate_outer e i hp]
    have hu : eliminate e i (flag {i} x Y) = ⟨_,regular_one e⟩ := conditional_undo e i x
    rw [hu,times_unit e,show eliminate e i p = p from hp]
  change times p (eliminate e i (flag {i} x (times Y f))) = _
  rw [← fixed_times e i p hp _ (eliminate_idem _ _ _),eliminate_outer e i hp,
    ← multiply_cut,← times_assoc,multiply_cut,← mask_times _ _ (times p Y) f,he,mask_times]
  exact congrArg (fun u => eliminate e i (flag {i} x u)) (DFunLike.congr_fun (multiply_one e) f)

theorem flag_atLetter (f : regular hk) : flag {i} x (atLetter e i x f) = flag {i} x f := by
  apply restricted_ext e
  have hx := atLetter_outside e i x f
  let u : regular hk := ⟨_,regular_one e⟩
  have ht := eliminate_outer e i hx (flag {i} x u)
  rw [multiply_cut,times_unit e,times_comm] at ht
  have hu : eliminate e i (flag {i} x (atLetter e i x f)) =
      times (eliminate e i (flag {i} x u)) (atLetter e i x f) :=
    ht.symm.trans (fixed_times e i _ (eliminate_idem _ _ _) _ hx)
  exact hu.trans (atLetter_condition e i x f)

theorem atLetter_times (f g : regular hk) :
    atLetter e i x (times f g) = times (atLetter e i x f) (atLetter e i x g) := by
  rw [← atLetter_outer e i x (atLetter_outside e i x f)]
  apply atLetter_mask
  rw [← mask_times _ _ (atLetter e i x f),flag_atLetter,mask_times]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
