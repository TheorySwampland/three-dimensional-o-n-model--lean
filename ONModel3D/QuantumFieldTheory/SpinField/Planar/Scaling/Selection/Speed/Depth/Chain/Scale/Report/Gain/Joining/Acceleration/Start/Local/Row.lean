module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Integrated

/-! The elementary signed rows are tested against measurable tables before they are combined. Their test on a diagram cannot see more than its support and the additional site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}
variable {C D : ℝ}


def budget (F : Frame κ) (X : Finset Site) (w : Flow.Family) :=
  X.card + Slot.size F w

theorem budget_nonneg (F : Frame κ) (X : Finset Site) (w : Flow.Family) :
    0 ≤ budget F X w := add_nonneg (Nat.cast_nonneg _) (cost_nonneg F w)

structure Row (F : Frame κ) (u r : ℝ) (X : Finset Site) (C : ℝ) where
  run : Fiber F u r X → N (Site × Fiber F u r X)
  test : ∀ f, Measurable fun w => N.eval _ (run w) f
  nonneg : 0 ≤ C
  bound : ∀ w, ‖run w‖ ≤ budget F X w.val * C
  located : ∀ (w : Fiber F u r X) {Y : Finset Site}, Y ⊆ X → Carrier F u r Y w.val →
    ∀ f : Table.Map (Site × Fiber F u r X),
      (∀ x, x.1 ∈ X → Carrier F u r (insert x.1 Y) x.2.val → f x = 0) →
      N.eval _ (run w) f = 0

def Image.row (P : Image F u r X b C) : Row F u r X (bill F b r * C) where
  run := P.run
  test := P.test
  nonneg := mul_nonneg (bill_pos F P.lower P.pos).le P.nonneg
  bound := P.bound
  located w _ hy hw f hf := P.located w hy hw f hf

namespace Row

def enlarge (P : Row F u r X C) (h : C ≤ D) : Row F u r X D :=
  { P with
    nonneg := P.nonneg.trans h
    bound := fun w => (P.bound w).trans (mul_le_mul_of_nonneg_left h (budget_nonneg ..)) }

def add (P : Row F u r X C) (Q : Row F u r X D) : Row F u r X (C+D) where
  run w := P.run w + Q.run w
  test f := by
    simp only [map_add,_root_.add_apply]
    exact (P.test f).add (Q.test f)
  nonneg := add_nonneg P.nonneg Q.nonneg
  bound w := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (P.bound w) (Q.bound w))
  located w _ hy hw f hf := by
    rw [map_add,_root_.add_apply,P.located w hy hw f hf,Q.located w hy hw f hf,add_zero]

def scaleBy (P : Row F u r X C) (c : ℝ) : Row F u r X (|c| * C) where
  run w := c • P.run w
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact (P.test f).const_mul _
  nonneg := mul_nonneg (abs_nonneg _) P.nonneg
  bound w := by
    rw [norm_smul,Real.norm_eq_abs,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (P.bound w) (abs_nonneg _)
  located w _ hy hw f hf := by
    rw [map_smul,_root_.smul_apply,P.located w hy hw f hf,smul_zero]

end Row

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
