module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Omitted

/-! The one-site omission relation is an identity of actual tests after reweighting by the inverse letter likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion
open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}
    {S : Finset Site} {i : Site}

omit [DecidableEq ι] in
theorem value_sum {I : Type*} (s : Finset I) (f : I → regular hk) (y : ↥S → A) :
    atomValue S y (∑ i ∈ s, f i) = ∑ i ∈ s, atomValue S y (f i) := by
  rw [atomValue,Submodule.coe_sum,map_sum]
  rfl

def adjust (e : Estimates hk) (i : Site) (w : Density ι e) (S : Finset Site)
    (f : regular hk) (d : ι →₀ ℕ) :=
  ∑ x : ↥({i} : Finset Site) → A, flag {i} x (read w S (times (undoLetter e i x) f) d)

omit [DecidableEq ι] in
theorem supported_flag {f : regular hk} (h : i ∈ S) (x : ↥({i} : Finset Site) → A)
    (hf : Supported S f) : Supported S (flag {i} x f) := by
  change (source hk).localize S (cut {i} x f.val) = _
  rw [cut_localize hk (singleton_subset_iff.mpr h),hf]
  rfl

theorem supported_adjust (w : Density ι e) (h : i ∈ S) (f : regular hk) (d : ι →₀ ℕ) :
    Supported S (adjust e i w S f d) :=
  Supported.sum _ _ fun x _ => supported_flag h x (supported_read _ _ _ _)

omit [DecidableEq ι] in
theorem adjust_value (w : Density ι e) (h : i ∈ S) (y : ↥S → A) (f : regular hk) (d : ι →₀ ℕ) :
    atomValue S y (adjust e i w S f d) =
      atomValue S y (read w S (times (undoLetter e i (project (singleton_subset_iff.mpr h) y)) f) d) := by
  rw [adjust,value_sum]
  simp only [atom_flag (singleton_subset_iff.mpr h)]
  simp

theorem missing_weight (w : Density ι e) (hi : i ∈ S) (f : regular hk) (d : ι →₀ ℕ) :
    let r := fun c => adjust e i w S ⟨_,regular_one e⟩ c
    ∑ a ∈ antidiagonal d, times (r a.1) (read w (S.erase i) f a.2) = adjust e i w S f d := by
  intro r
  apply atom_identify (Supported.sum _ _ fun _ _ => (supported_adjust w hi _ _).times
    ((supported_read w _ f _).mono (erase_subset _ _))) (supported_adjust w hi _ _)
  intro y
  rw [value_sum]
  obtain ⟨V,hv,rfl⟩ : ∃ V : Finset Site, i ∉ V ∧ S = insert i V :=
    ⟨S.erase i,notMem_erase _ _,(insert_erase hi).symm⟩
  let x := project (singleton_subset_iff.mpr hi) y
  let z := Letter.Reverse.Events.tail i V y
  have he := w.spare hv x z f
  have hj : adjoin i V x z = y := adjoin_eq i V y
  rw [hj] at he
  have ht : times (undoLetter e i x) ⟨_,regular_one e⟩ = undoLetter e i x :=
    (times_comm _ _).trans (DFunLike.congr_fun (multiply_one e) _)
  unfold x at ht
  simp only [atom_times (supported_adjust w hi _ _),erase_insert hv,
    atom_table (supported_read w V f _) (subset_insert i V),adjust_value w hi,ht]
  have hs := congrArg (coeff d) he
  rw [coeff_mul] at hs
  exact hs.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
