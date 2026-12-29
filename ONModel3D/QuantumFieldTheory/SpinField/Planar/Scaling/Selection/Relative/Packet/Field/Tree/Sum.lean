module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Block
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Window.Expansion

/-! Read a power of the restart operator as one posterior applied to
all fine translates. The odd cubical grid gives each site exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Meet MeasureTheory Filter Stress
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extent grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a Δ : ℝ}

open Reading Reading.Orbit Restart.Layer LocalTest

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {hk : K.push q = q} (hh : Homogeneous q)

private theorem cube_sum {L : Type} [AddCommMonoid L] (m r : ℕ) (f : Site → L) :
    (∑ x ∈ box (combine m r), f x) =
      ∑ i ∈ box m, ∑ j ∈ box r, f (width r • i + j) := by
  have h := Fintype.sum_equiv (grid m r)
    (fun p => f (width r • p.1.val + p.2.val)) (fun j => f j.val) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  rw [← Finset.sum_coe_sort _ f,← h,← Finset.sum_coe_sort (box m)
    (fun i => ∑ j ∈ box r, f (width r • i + j))]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_coe_sort (box r) (fun j => f (width r • i.val + j))

theorem whole (e : Estimates hk) (t : ℕ) (F : regular hk) :
    ((advance hh e ^ (t+1)) F).val =
      ∑ i ∈ box (extent m t), (Orbit.step hk ^ (t+1))
        (Restart.Layer.translate hh i F.val) := by
  induction t with
  | zero => rw [pow_one,pow_one,Tree.extent,advance_apply]
  | succ t ih =>
    rw [pow_succ' (advance hh e),mul_apply_eq_comp,advance_apply,ih,Tree.extent,cube_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Window.move_posterior hk hh,Restart.Layer.translate_add,ContinuousLinearMap.comp_apply,
      pow_succ' _ (t+1),mul_apply_eq_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
