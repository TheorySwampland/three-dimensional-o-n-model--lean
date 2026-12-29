module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Piece
import Mathlib.Tactic.Ring

/-! Read a finite coarse test on a genuine atom and omit one letter by the actual channel mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory MvPowerSeries
open Meet.Reading.Orbit.Insertion
open scoped RealInnerProductSpace

variable {ι : Type*} {e : Estimates hk} {S T : Finset Site}

def atomValue (S : Finset Site) (x : ↥S → A) (f : regular hk) :=
  (source hk).average S x f.val

theorem atom_identify {f g : regular hk} (hf : Supported S f) (hg : Supported S g)
    (h : ∀ y, atomValue S y f = atomValue S y g) : f = g := by
  apply Subtype.ext
  refine hf.symm.trans (Eq.trans ?_ hg)
  rw [Sample.localize_apply,Sample.localize_apply,Sample.projection,Sample.projection]
  exact congrArg ((Hilbert.tests q).expand S) (funext h)

theorem atom_table {f : regular hk} (hf : Supported S f) (h : S ⊆ T) (y : ↥T → A) :
    atomValue T y f = atomValue S (project h y) f := by
  exact (congrArg ((source hk).average T y) hf.symm).trans (tower hk h y f.val)

theorem cut_value {f : regular hk} (hf : Supported S f) (x : ↥S → A) :
    cut S x f.val = atomValue S x f • (Hilbert.tests q).word S x := by
  refine (congrArg (cut S x) (show f.val = _ from hf.symm)).trans ?_
  rw [Sample.localize_apply,Sample.projection]
  exact restrict_expand S x _

theorem atom_times {f g : regular hk} (hf : Supported S f) (x : ↥S → A) :
    atomValue S x (times f g) = atomValue S x f * atomValue S x g := by
  apply mul_left_cancel₀ ((source hk).positive S x).ne'
  unfold atomValue
  rw [← inner_average hk,word_times,cut_value hf x,real_inner_smul_left,inner_average hk]

  unfold atomValue
  ring

theorem atom_flag (h : S ⊆ T) (x : ↥S → A) (y : ↥T → A) (f : regular hk) :
    atomValue T y (flag S x f) = if project h y = x then atomValue T y f else 0 :=
  cut_average hk h x y f.val

theorem atom_inner (e : Estimates hk) (S : Finset Site) (x : ↥S → A) (f : regular hk) :
    entries q S x * atomValue S x (finite_step e S f) =
      ⟪(Hilbert.tests q).word S x,(reverse e f).val⟫ :=
  (inner_average hk S x _).symm.trans (stage_inner e le_rfl _ f)

theorem omit_atom (e : Estimates hk) {i : Site} (h : i ∉ S)
    (x : ↥({i} : Finset Site) → A) (y : ↥S → A) (f : regular hk) :
    entries q (insert i S) (adjoin i S x y) *
      atomValue (insert i S) (adjoin i S x y) (finite_step e (insert i S) f) =
    entries q S y * atomValue S y (finite_step e S ((label (hk := hk)).pull K {i} x f)) := by
  rw [atom_inner,atom_inner]
  rw [← cut_insert h,cut_inner]
  exact (condition_inner h y _).symm.trans ((congrArg
    (fun z : regular hk => ⟪(Hilbert.tests q).word S y,z.val⟫) (eliminate_insert e i x f)).trans
      (condition_inner h y _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
