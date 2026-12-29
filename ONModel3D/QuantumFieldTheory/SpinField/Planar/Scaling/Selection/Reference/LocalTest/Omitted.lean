module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtomRead

/-! Deleting a report divides the full tilted prediction of a likelihood-corrected input by that same correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Meet.Reading.Orbit.Insertion
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk} {S : Finset Site}

def undoLetter (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A) : regular hk :=
  ⟨reciprocal K q {i} x,by
    exact Submodule.sum_mem _ fun y _ => (regular hk).smul_mem _ (regular_word e _ y)⟩

theorem undo_times (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)
    (f : regular hk) :
    (label (hk := hk)).pull K {i} x (times f (undoLetter e i x)) = f := by
  rw [← times_pull]
  have he : (label (hk := hk)).pull K {i} x (undoLetter e i x) = ⟨_,regular_one e⟩ := by
    apply Subtype.ext
    rw [read_label]
    exact cancel K q _ _
  rw [he,times_comm]
  exact DFunLike.congr_fun (multiply_one e) f

namespace Density

variable (w : Density ι e)

def scalar (S : Finset Site) (y : ↥S → A) (f : regular hk) : MvPowerSeries ι ℝ :=
  fun d => atomValue S y (read w S f d)

def field (S : Finset Site) (y : ↥S → A) : MvPowerSeries ι ℝ :=
  fun d => atomValue S y (finite_step e S (w.entry d))

def jointLaw (S : Finset Site) (y : ↥S → A) (f : regular hk) : MvPowerSeries ι ℝ :=
  fun d => entries q S y * atomValue S y (finite_step e S (times (w.entry d) f))

omit [DecidableEq ι] in
theorem field_one (x : ↥S → A) : constantCoeff (w.field S x) = 1 := by
  change atomValue S x (finite_step e S (w.entry 0)) = 1
  rw [w.initial,finite_one]
  exact (source hk).average_one S x

theorem probability (x : ↥S → A) (f : regular hk) :
    C (entries q S x) * w.field S x * w.scalar S x f = w.jointLaw S x f := by
  ext d
  rw [mul_assoc,coeff_C_mul,coeff_mul]
  refine congrArg (entries q S x * ·) ?_
  have he := congrArg (fun z : regular hk => atomValue S x z) (weighted_read w S f d)
  change (source hk).average S x (∑ a ∈ antidiagonal d,
    times (finite_step e S (w.entry a.1)) (read w S f a.2)).val = _ at he
  rw [Submodule.coe_sum,map_sum] at he
  refine (sum_congr rfl fun a _ => ?_).trans he
  exact (atom_times (Supported.step e S (w.entry a.1)) x).symm

omit [DecidableEq ι] in
theorem missing_joint {i : Site} (hi : i ∉ S) (x : ↥({i} : Finset Site) → A)
    (y : ↥S → A) (f : regular hk) :
    w.jointLaw (insert i S) (adjoin i S x y) (times (undoLetter e i x) f) =
      w.jointLaw S y f := by
  apply MvPowerSeries.ext
  intro d
  change entries q _ _ * atomValue _ _ (finite_step e _ (times (w.entry d) _)) = _
  rw [← times_assoc,omit_atom e hi,times_comm (times (w.entry d) _),← times_assoc,times_comm f (w.entry d),undo_times]
  rfl

theorem spare {i : Site} (hi : i ∉ S) (x : ↥({i} : Finset Site) → A)
    (y : ↥S → A) (f : regular hk) :
    w.scalar (insert i S) (adjoin i S x y) (times (undoLetter e i x) f) =
      w.scalar (insert i S) (adjoin i S x y) (undoLetter e i x) * w.scalar S y f := by
  let a := adjoin i S x y
  have hm : constantCoeff (C (entries q (insert i S) a) * w.field (insert i S) a) ≠ 0 := by
    rw [map_mul,constantCoeff_C,field_one,mul_one]
    exact ((source hk).positive _ _).ne'
  have hu : C (entries q (insert i S) a) * w.field (insert i S) a ≠ 0 :=
    fun h => hm (by rw [h,map_zero])
  apply mul_left_cancel₀ hu
  rw [w.probability,← mul_assoc,w.probability,w.missing_joint hi]
  let u : regular hk := ⟨_,regular_one e⟩
  have ht : times (undoLetter e i x) u = undoLetter e i x :=
    (times_comm _ _).trans (DFunLike.congr_fun (multiply_one e) _)
  rw [← ht,w.missing_joint hi]
  have hz : w.jointLaw S y u = C (entries q S y) * w.field S y := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_C_mul]
    exact congrArg (entries q S y * ·) (congrArg (fun t => atomValue S y (finite_step e S t))
      ((times_comm (w.entry d) u).trans (DFunLike.congr_fun (multiply_one e) _)))
  rw [hz,w.probability]

end Density

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
