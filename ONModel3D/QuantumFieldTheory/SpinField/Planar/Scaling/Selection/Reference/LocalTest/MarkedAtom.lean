module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MissingFormula

/-! Multiplication by the predicted reciprocal likelihood transfers a missing-site read to the full posterior on the chosen letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk} {S : Finset Site} {i : Site}

theorem Density.transfer (w : Density ι e) (hi : i ∉ S) (x : ↥({i} : Finset Site) → A)
    (y : ↥S → A) (f : regular hk) :
    w.scalar (insert i S) (adjoin i S x y) (undoLetter e i x) *
      w.scalar S y ((label (hk := hk)).pull K {i} x f) =
      w.scalar (insert i S) (adjoin i S x y) f := by
  rw [← w.spare hi]
  have hu : times (undoLetter e i x) ((label (hk := hk)).pull K {i} x f) = f := by
    rw [times_pull,times_comm,undo_times]
  rw [hu]

theorem read_transfer (w : Density ι e) (hi : i ∈ S) (x : ↥({i} : Finset Site) → A)
    (f : regular hk) (d : ι →₀ ℕ) :
    flag {i} x (∑ a ∈ antidiagonal d, times (read w S (undoLetter e i x) a.1)
      (read w (S.erase i) ((label (hk := hk)).pull K {i} x f) a.2)) =
        flag {i} x (read w S f d) := by
  refine atom_identify (supported_flag hi x (Supported.sum _ _ fun _ _ =>
    (supported_read w S _ _).times ((supported_read w _ _ _).mono (erase_subset _ _))))
      (supported_flag hi x (supported_read _ _ _ _)) ?_
  intro y
  rw [atom_flag (singleton_subset_iff.mpr hi),atom_flag (singleton_subset_iff.mpr hi)]
  split
  · rename_i h
    obtain ⟨V,hv,rfl⟩ : ∃ V : Finset Site, i ∉ V ∧ S = insert i V :=
      ⟨S.erase i,notMem_erase _ _,(insert_erase hi).symm⟩
    subst x
    let z := Letter.Reverse.Events.tail i V y
    have he := w.transfer hv (project (singleton_subset_iff.mpr hi) y) z f
    have hj : adjoin i V (project (singleton_subset_iff.mpr hi) y) z = y := adjoin_eq i V y
    rw [hj] at he
    have hs := congrArg (coeff d) he
    rw [coeff_mul] at hs
    rw [value_sum]
    simp only [atom_times (supported_read w _ _ _),erase_insert hv,
      atom_table (supported_read w V _ _) (subset_insert i V)]
    exact hs
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
