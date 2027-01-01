module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Physical

/-! The intrinsic test for a protected pair uses chord lengths and the physical units at the two centres. The common reading pole must stay outside enlarged outer balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Network Network.Flow
open Atlas (Space)
open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Graph

variable {g : Graph} {B D : ℝ}

variable {A : ℝ}


def holeScale (g : Graph) (D : ℝ) (i : Fin g.word.1) :=
  Atlas.unit (g.word.2 i).center * (g.word.2 i).hole D

def Separate (g : Graph) (D B : ℝ) (i j : Fin g.word.1) :=
  D * g.finalScale B i + D * g.finalScale B j < dist (g.point i) (g.point j)

def Enclosed (g : Graph) (D B : ℝ) (i j : Fin g.word.1) :=
  dist (g.point i) (g.point j) + D * g.finalScale B i < g.holeScale D j

def Protected (g : Graph) (D B : ℝ) :=
  Pairwise fun i j => g.Separate D B i j ∨ g.Enclosed D B i j ∨ g.Enclosed D B j i

def Clearance (g : Graph) (D B : ℝ) (w : Space) :=
  ∀ i, D * g.finalScale B i ≤ dist (g.point i) (-w)

theorem final_pos (hB : 1 ≤ B) (i : Fin g.word.1) : 0 < g.finalScale B i :=
  (g.initial_pos i).trans_le (initial_le hB i)

theorem hole_le (hD : 1 ≤ D) (hB : 1 ≤ B) (i : Fin g.word.1) :
    g.holeScale D i ≤ g.finalScale B i :=
  (mul_le_mul_of_nonneg_left ((g.word.2 i).hole_le hD) (Atlas.unit_pos _).le).trans
    (initial_le hB i)

theorem place_hole (g : Graph) (w : Space) (D : ℝ) (i : Fin g.word.1) :
    Atlas.unit ((g.place w).2 i).center * ((g.place w).2 i).hole D = g.holeScale D i := by
  have h (z : Space) (x : Item) : (item z w x).hole D = (scale z w x.center).val * x.hole D := by
    cases x with
    | inl => simp only [item,Item.hole,Sum.elim_inl,mul_zero]
    | inr t =>
      change (scale z w t.1).val * t.2.1.val / D = (scale z w t.1).val * (t.2.1.val / D)
      exact mul_div_assoc ..
  simp only [place,center,h,scale,holeScale]
  rw [← mul_assoc,mul_comm (Atlas.unit _),div_mul_cancel₀ _ (Atlas.unit_pos _).ne']

theorem hole_weaken (g : Graph) (hA : 0 < A) (hD : 4*A ≤ D) (i : Fin g.word.1) :
    4 * g.holeScale D i ≤ g.holeScale A i := by
  rw [holeScale,holeScale,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Atlas.unit_pos _).le
  have h (x : Item) : 4 * x.hole D ≤ x.hole A := by
    cases x with
    | inl => exact (mul_zero _).le
    | inr t =>
      have hp : 0 < t.2.1.val := t.2.1.property
      have hd : 0 < D := by linarith only [hA,hD]
      change 4 * (t.2.1.val / D) ≤ t.2.1.val / A
      field_simp
      exact hD
  exact h _

theorem Clearance.safe (h : g.Clearance D B w) (hD : 1 ≤ D) (hB : 1 ≤ B) :
    g.Safe B w :=
  fun i => (le_mul_of_one_le_left (final_pos hB i).le hD).trans (h i)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
