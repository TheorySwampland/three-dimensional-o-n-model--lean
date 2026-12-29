module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Reweight

/-! The leading denominator cancels against the actual finite conditional probability of the disclosed letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion MvPowerSeries

variable {ι : Type*} {e : Estimates hk} {i : Site} {S : Finset Site}

def restrictTest (e : Estimates hk) (S : Finset Site) (f : regular hk) : regular hk :=
  ⟨(source hk).localize S f.val,by
    rw [Sample.localize_apply,Sample.projection,Tests.expand]
    exact Submodule.sum_mem _ fun x _ => (regular hk).smul_mem _ (regular_word e _ x)⟩

def disclosed (e : Estimates hk) (i : Site) (S : Finset Site) :=
  ∑ x : ↥({i} : Finset Site) → A, flag {i} x
    (restrictTest e (S.erase i) ⟨_,regular_word e {i} x⟩)

theorem supported_disclosed (e : Estimates hk) (hi : i ∈ S) : Supported S (disclosed e i S) :=
  Supported.sum _ _ fun x _ => supported_flag hi x
    (Sample.localize_large _ (erase_subset _ _) _)

theorem times_unit (e : Estimates hk) (f : regular hk) :
    times f ⟨_,regular_one e⟩ = f :=
  (times_comm _ _).trans (DFunLike.congr_fun (multiply_one e) _)

theorem disclosed_adjust (w : Density ι e) (hi : i ∈ S) :
    times (disclosed e i S) (adjust e i w S ⟨_,regular_one e⟩ 0) = ⟨_,regular_one e⟩ := by
  apply atom_identify ((supported_disclosed e hi).times (supported_adjust w hi _ _)) (Supported.one e S)
  intro y
  rw [atom_times (supported_disclosed e hi),adjust_value w hi,times_unit e]
  rw [disclosed,value_sum]
  simp only [atom_flag (singleton_subset_iff.mpr hi)]
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  simp only [Insertion.read,coeff_zero_eq_constantCoeff,Density.initial_read]
  change _ * (source hk).average S y (Reverse.stage (source hk) K q S _) = _
  rw [← Reverse.project _ hk]
  refine (on_atom hk (Subset.refl S) hi _ y rfl).trans ?_
  exact ((source hk).average_one S y).symm

variable [DecidableEq ι]

theorem deleted_formula (w : Density ι e) (hi : i ∈ S) (f : regular hk) (d : ι →₀ ℕ) :
    read w (S.erase i) f d =
      times (disclosed e i S) (adjust e i w S f d -
        ∑ a ∈ earlier d, times (adjust e i w S ⟨_,regular_one e⟩ a.1) (read w (S.erase i) f a.2)) := by
  have he := missing_weight w hi f d
  dsimp only at he
  rw [← add_sum_erase _ _ (show (0,d) ∈ antidiagonal d from mem_antidiagonal.mpr (zero_add d))] at he
  rw [← he,earlier,add_sub_cancel_right,← times_assoc,disclosed_adjust w hi,
    times_comm,times_unit e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
