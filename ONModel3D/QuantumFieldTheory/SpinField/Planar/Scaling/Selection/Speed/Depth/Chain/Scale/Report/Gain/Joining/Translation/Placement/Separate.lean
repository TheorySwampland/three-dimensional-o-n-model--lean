module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Address

/-! At a nonzero evaluation the open child cell is unique. The same assertion holds in every chart that preserves intersections of nonzero tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root
variable {i j : Index} {y z : Site} {x : Point 2} {n : ℕ}

theorem overlap (ha : ancestor m n y = ancestor m n z)
    (hi : (address m n y i).val x ≠ 0) (hj : (address m n z j).val x ≠ 0) :
    y = z ∧ ∃ w, i.val w ≠ 0 ∧ j.val w ≠ 0 := by
  induction n generalizing y z i j with
  | zero => exact ⟨ha,x,hi,hj⟩
  | succ n ih =>
    rw [ancestor,ancestor] at ha
    rw [address] at hi hj
    obtain ⟨he,p,hp,hq⟩ := ih ha hi hj
    have ho := digit_unique hp hq
    have hh : y = z := by
      have eq := congrArg (fun a : ↥(box m) => a.val) ho
      change y-width m • Block.index 0 m y = z-width m • Block.index 0 m z at eq
      rw [he] at eq
      exact sub_left_inj.mp eq
    subst z
    exact ⟨rfl,(width m:ℝ) • p - embed (offset m y).val,hp,hq⟩

def Reflects (g : Index → SpinTest 2) : Prop :=
  ∀ i j x, g i x ≠ 0 → g j x ≠ 0 → ∃ y, i.val y ≠ 0 ∧ j.val y ≠ 0

def region (m n : ℕ) (z : Site) (g : Index → SpinTest 2) (L : Finset Index) :=
  {x | ∃ i ∈ L, g (address m n z i) x ≠ 0}

theorem Reflects.separate {g : Index → SpinTest 2} (hg : Reflects g)
    {L : Finset Index} (ha : ancestor m n y = ancestor m n z)
    (hy : x ∈ region m n y g L) (hz : x ∈ region m n z g L) : y = z := by
  obtain ⟨i,_,hi⟩ := hy
  obtain ⟨j,_,hj⟩ := hz
  obtain ⟨_,hi,hj⟩ := hg _ _ _ hi hj
  exact (overlap ha hi hj).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
