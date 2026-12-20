module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Vanish
import all ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Ergodic
import Mathlib.Tactic.Ring

/-! Finite cylinder identities for both colors and the error estimate
in scalar-phase/README.md (16). Both source measures use the original
partition functions, including when their masses approach zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

variable {β : ℝ}

abbrev Record (S : Finset LatticeBond) := ↥S → Digit × Digit

def record (S : Finset LatticeBond) (ω : Net) : Record S :=
  fun e => (ω.1 e.val,ω.2 e.val)

theorem record_measurable (S : Finset LatticeBond) : Measurable (record S) :=
  measurable_sample S

theorem record_eq (S : Finset LatticeBond) (a : Record S) :
    record S ⁻¹' {a} = cylinder S (Prod.fst ∘ a) ×ˢ cylinder S (Prod.snd ∘ a) :=
  sample_singleton _ _

theorem line_vanish (b : Colour) (hb : 0 < β) (S : Finset LatticeBond) (a : ↥S → Digit) :
    Vanish fun x y => (source b hb x y).real (cylinder S a) -
      (current b hb).real (cylinder S a) * readings (state b β) (pair x y) := by
  have he (x y : Site) : (source b hb x y).real (cylinder S a) -
      (current b hb).real (cylinder S a) * readings (state b β) (pair x y) =
      defect (state b β) x y (table β S a) := by
    rw [current_cylinder,source_cylinder,mul_comm (pair x y)]
    rfl
  simp only [he]
  exact vanish_even b hb (table_even β S a)

def residual (hb : 0 < β) (A : Set Net) (x y : Site) : ℝ :=
  (joint hb x y).real A - (law hb).real A * (joint hb x y).real Set.univ

theorem residual_rect (hb : 0 < β) (S : Finset LatticeBond) (a : Record S) :
    Vanish (residual hb (record S ⁻¹' {a})) := by
  rw [record_eq]
  let R := cylinder S (Prod.fst ∘ a)
  let B := cylinder S (Prod.snd ∘ a)
  let U (x y : Site) := (source true hb x y).real R
  let V (x y : Site) := (source false hb x y).real B
  let A (x y : Site) := (current true hb).real R * readings (state true β) (pair x y)
  let C (x y : Site) := (current false hb).real B * readings (state false β) (pair x y)
  have hr : Vanish (fun x y => (U x y - A x y) * V x y) := by
    refine (line_vanish true hb S (Prod.fst ∘ a)).dominated (c := 1) fun x y => ?_
    rw [abs_mul,one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((abs_of_nonneg measureReal_nonneg).trans_le (source_le_one _ _ _ _ _))
  have hs : Vanish (fun x y => A x y * (V x y - C x y)) := by
    refine (line_vanish false hb S (Prod.snd ∘ a)).dominated (c := 1) fun x y => ?_
    rw [abs_mul,one_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    unfold A
    rw [abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_right measureReal_nonneg (abs_readings_pair _ _ _)).trans
      (source_le_one _ _ _ _ _)
  have he : residual hb (R ×ˢ B) = fun x y =>
      (U x y - A x y) * V x y + A x y * (V x y - C x y) := by
    funext x y
    rw [residual,joint_rect,law,joint_rect,joint_mass]
    change U x y * V x y - _ = _
    rw [mul_mul_mul_comm]
    change U x y * V x y - A x y * C x y = _
    ring
  rw [he]
  exact hr.add hs

theorem residual_finite (hb : 0 < β) (S : Finset LatticeBond) (T : Finset (Record S)) :
    Vanish (residual hb (record S ⁻¹' ↑T)) := by
  have h (x y : Site) : (joint hb x y).real (record S ⁻¹' ↑T) =
      ∑ a ∈ T, (joint hb x y).real (record S ⁻¹' {a}) :=
    (sum_measureReal_preimage_singleton T
      (fun a _ => record_measurable S (measurableSet_singleton a))).symm
  simp only [show residual hb (record S ⁻¹' ↑T) =
      (fun x y => ∑ a ∈ T, residual hb (record S ⁻¹' {a}) x y) by
    funext x y
    rw [residual,h,law,h,Finset.sum_mul,← Finset.sum_sub_distrib]
    rfl]
  exact Vanish.sum T _ (fun a _ => residual_rect hb S a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
