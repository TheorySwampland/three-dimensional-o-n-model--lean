module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Push

/-! Upgrade an entire finite layer of letters with an arbitrary
positive finite channel. The unmarked partition and its vacuum
factor survive this operation exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference Function
open UniqueCFT.Report (Law)
open scoped Classical

variable {X I B Y A : Type*} [CommRing A] [Algebra ℝ A] [Fintype B] [Fintype Y]
    {U : I → Finset X} {G : Gas I} {s : Finset I} {c : Finset X}
    {p : X → B → A} {a w : I → ℝ} (d : ∀ i, (↥(U i) → B) → A)
    (x : X → B) (K : (↥c → B) → Law Y)

def row (G : Gas I) (s : Finset I) (U : I → Finset X) (p : X → B → A)
    (d : ∀ i, (↥(U i) → B) → A) (x : X → B) (K : (↥c → B) → Law Y) :=
  push K (fun y => ∑ t ∈ G.families s, letters U c p d t (updateFinset x c y))

theorem row_sum (h : Supports G s U c) (hp : ∀ i, ∑ b, p i b = 1) :
    ∑ z, row G s U p d x K z = G.partition (fun i => ∑ y, d i y) s := by
  rw [row,sum_push]
  exact sum_partition d x h hp

theorem row_extract (h : Supports G s U c) (ha : G.Small a w s)
    (p : X → B → A) (z : Y) :
    row G s U p d x K z = Real.exp (G.pressure a s) •
      ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset, (∏ f ∈ q, G.adjustment a f) •
        push K (fun y => letters U c p (center U p d a) b (updateFinset x c y)) z := by
  unfold row push
  simp_rw [extract_letters d h ha p]
  simp only [smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun y _ => ?_
  rw [smul_comm ((K y).mass z),smul_comm ((K y).mass z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
