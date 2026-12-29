module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Blend

/-! A masked reciprocal at order zero gives a genuine exterior inverse and permits triangular cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion MvPowerSeries Reference.Action Reference.Action.Series

variable {e : Estimates hk} {i : Site}

theorem conditional_undo (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A) :
    eliminate e i (flag {i} x (reverse e (undoLetter e i x))) = ⟨_,regular_one e⟩ := by
  rw [show flag {i} x = (label (hk := hk)).mark {i} x from rfl,eliminate_insert]
  have hu : (label (hk := hk)).pull K {i} x (undoLetter e i x) = ⟨_,regular_one e⟩ := by
    apply Subtype.ext
    rw [read_label]
    exact cancel K q _ _
  rw [hu]
  apply Subtype.ext
  change condition q i (step hk (Hilbert.tests q).one) = _
  rw [Orbit.constant hk,condition_one]

theorem mask_times (S : Finset Site) (x : ↥S → A) (f g : regular hk) :
    times (flag S x f) g = flag S x (times f g) := by
  rw [times_comm,multiply_cut,times_comm]

theorem letter_inverse (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)
    {p : regular hk} (hp : eliminate e i p = p)
    (he : flag {i} x (times (reverse e (undoLetter e i x)) p) = flag {i} x ⟨_,regular_one e⟩) :
    ∃ z, times z p = ⟨_,regular_one e⟩ := by
  let r := reverse e (undoLetter e i x)
  refine ⟨eliminate e i (times (flag {i} x r) r),?_⟩
  rw [times_comm,← fixed_times e i _ hp _ (eliminate_idem _ _ _),eliminate_outer e i hp,
    ← times_assoc,times_comm p,mask_times,show r = reverse e (undoLetter e i x) from rfl,he,mask_times]
  have hu : times ⟨_,regular_one e⟩ r = r := DFunLike.congr_fun (multiply_one e) _
  rw [hu]
  exact conditional_undo e i x

variable {ι : Type*} [DecidableEq ι] {x y : Series ι (regular hk)}

theorem blend_cancel (e : Estimates hk) {p : Series ι (regular hk)}
    (hp : ∃ z, times z (Series.term 0 p) = ⟨_,regular_one e⟩)
    (h : blend p x = blend p y) : x = y := by
  obtain ⟨z,hz⟩ := hp
  apply Series.ext
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have he := congrArg (Series.term d) h
    have hv : (0,d) ∈ antidiagonal d := mem_antidiagonal.mpr (zero_add d)
    rw [blend_term,blend_term,← add_sum_erase _ _ hv,← add_sum_erase _
      (fun a => times (Series.term a.1 p) (Series.term a.2 y)) hv] at he
    have hv' : (∑ a ∈ earlier d, times (Series.term a.1 p) (Series.term a.2 x)) =
        ∑ a ∈ earlier d, times (Series.term a.1 p) (Series.term a.2 y) :=
      sum_congr rfl fun a ha => congrArg (times (Series.term a.1 p)) (ih _ (earlier_mem ha).2)
    unfold earlier at hv'
    rw [hv'] at he
    have hu := congrArg (times z) (add_right_cancel he)
    rw [← times_assoc,← times_assoc,hz] at hu
    exact (DFunLike.congr_fun (multiply_one e) _).symm.trans (hu.trans
      (DFunLike.congr_fun (multiply_one e) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
