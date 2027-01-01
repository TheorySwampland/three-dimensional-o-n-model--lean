module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Choice

/-! Restrict the marked expansion to a finite family while retaining the independent price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

variable {S : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000 in
theorem layer_choices (q : ℝ) (hS : Covers m H Y S) (d s : ℕ) :
    layer g η q Y d s = ∑ p ∈ choices m H S Y,
      if s = size p.1 then price p.1 • contribution g η q Y d p else 0 := by
  rw [layer,← sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro p hd
    obtain ⟨hD,hs⟩ := mem_filter.mp hd
    obtain ⟨_,hc,hy⟩ := mem_choices.mp hD
    exact mem_fiber.mpr ⟨hc,hy.symm ▸ Register.anchor_mem (hy ▸ hc.2.1),hs.symm⟩
  · intro p hd hn
    have hs := (mem_fiber.mp hd).2.2
    have hh : ¬ Matches m H Y d p := fun he => hn (mem_filter.mpr
      ⟨mem_choices.mpr ⟨hS p he.1 he.2.1,he.1,he.2.1⟩,hs.symm⟩)
    rw [contribution,dite_eq_right hh]
    exact ContinuousMultilinearMap.ext fun _ => smul_zero _

set_option synthInstance.maxHeartbeats 140000 in
theorem coefficient_choices (q : ℝ) (hS : Covers m H Y S) (d : ℕ) :
    coefficient g η q Y d =
      ∑ p ∈ choices m H S Y, price p.1 • contribution g η q Y d p := by
  simp only [coefficient,layer_choices g η q hS]
  apply HasSum.tsum_eq
  exact hasSum_sum fun p _ => hasSum_ite_eq (size p.1) (price p.1 • contribution g η q Y d p)

def selected (q : ℝ) (x : Pair F u r) (i : ↥(choices m H S Y)) : Space F u r Y :=
  let hi := (mem_choices.mp i.property).2
  price i.val.1 • cast (congrArg (Space F u r) hi.2) (merge g η hi.1.1 i.val.2 q (fun _ => x))

set_option synthInstance.maxHeartbeats 140000 in
theorem contribution_eval (q : ℝ) (x : Pair F u r) (i : ↥(choices m H S Y)) (d : ℕ) :
    (price i.val.1 • contribution g η q Y d i.val) (fun _ => ((0:ℝ),x)) =
      if d = i.val.1.card then selected g η q x i else 0 := by
  have hi := (mem_choices.mp i.property).2
  by_cases hd : d = i.val.1.card
  · subst d
    have ht : Matches m H Y i.val.1.card i.val := ⟨hi.1,hi.2,rfl⟩
    rw [ite_eq_left rfl,contribution,dite_eq_left ht]
    suffices ∀ Z (e : output m i.val.2 = Z),
        (price i.val.1 • term g η hi.1.1 i.val.2 q e rfl) (fun _ => ((0:ℝ),x)) =
          price i.val.1 • cast (congrArg (Space F u r) e) (merge g η hi.1.1 i.val.2 q (fun _ => x)) from
      this Y hi.2
    rintro Z rfl
    rfl
  rw [ite_eq_right hd,contribution,dite_eq_right (show ¬ Matches m H Y d i.val from
    fun hh => hd hh.2.2.symm)]
  exact smul_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
