module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Left
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Refine

/-! Combine the four one-sided estimates without changing which digits
or exterior columns they use. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory UniqueCFT.Entropy
open Plane (block layer)
open Plane.Bridge (Config)
open Recovery.Block.Variation (cell)

variable {I J K L : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B P Q : Finset Sweep.Site}

theorem right_plane (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (n m : ℕ) (b : Head B Q m → J) :
    left ν.toMeasure (head B Q m) (rest A Q P n m) (Label.tag b) =
      Label.rightError b (Label.Plane.array (Plane.data ν) (block m (layer n))
        (Plane.block_mono le_rfl ha) (Plane.block_mono le_rfl hb) (Plane.block_disjoint m hd)) := by
  rw [Label.Plane.right_swap]
  exact left_plane ν hb ha hd.symm n m b

theorem ring_joint {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (ν : Measure Config) [IsFiniteMeasure ν] {r : Config → X} {g : Config → Y}
    (hr : Measurable r) (hg : Measurable g) (a : X → I) (b : Y → J) :
    Label.ringError a b (fun w => ν.real (cell (fun x => (r x,g x)) w)) =
      left ν r g a + left ν g r b := by
  let p (w : X × Y) := ν.real (cell (fun x => (r x,g x)) w)
  have h (u : X) (v : Y) : ν.real (cell r u ∩ cell g v) = p (u,v) := by
    unfold p
    congr 1
    ext x
    simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
  rw [Label.ringError_eq_ringLeft, left_joint r hg a h,
    left_joint g hr b (p := fun w => p w.swap) (fun v u => by rw [Set.inter_comm]; exact h u v)]
  rfl

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {ν : ProbabilityMeasure Config} {d : ℝ}

theorem ring_refined (m : ℕ) (a : Rim A P m → I) (b : Rim B Q m → J)
    (c : Rim A P m → K) (e : Rim B Q m → L)
    (ha : left ν.toMeasure (rim A P m) (rim B Q m) a ≤ d)
    (hb : left ν.toMeasure (rim B Q m) (rim A P m) b ≤ d) :
    let q := rows (block m A) (block m B) (block m P) (block m Q)
    Label.ringError (fun x => (a x,c x)) (fun y => (b y,e y))
      (fun w => ν.toMeasure.real (cell (ring q) w)) ≤ 2 * (d + d) := by
  let p (w : Rim A P m × Rim B Q m) :=
    ν.toMeasure.real (cell (fun x => (rim A P m x,rim B Q m x)) w)
  refine (Label.ringError_refine p (fun _ => measureReal_nonneg) a b c e).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [show Label.ringError a b p = _ from
    ring_joint ν.toMeasure (measurable_rim _ _ _) (measurable_rim _ _ _) a b]
  exact add_le_add ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
