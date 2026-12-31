module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Choice

/-! Restrict the size expansion to a finite set containing
the child supports of every packet over a given output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (fiber mem_fiber constant)
open Translation.Packet (choices mem_choices)
open scoped ENNReal
variable {S : Finset (Finset Site)}
local notation "Input" => ℝ × Pair F u r

def Covers (m : ℕ) (H : ℝ) (Y : Finset Site) (S : Finset (Finset Site)) : Prop :=
  ∀ D, Register.Cluster m H D → output m D = Y → D ⊆ S

theorem layer_choices (q : ℝ) (hS : Covers m H Y S) (d s : ℕ) :
    layer g η q Y d s = ∑ D ∈ choices m H S Y,
      if s = size D then contribution g η q Y d D else 0 := by
  rw [layer,← sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro D hd
    obtain ⟨hD,hs⟩ := mem_filter.mp hd
    obtain ⟨_,hc,hy⟩ := mem_choices.mp hD
    exact mem_fiber.mpr ⟨hc,hy.symm ▸ Register.anchor_mem (hy ▸ hc.2.1),hs.symm⟩
  · intro D hd hn
    have hs := (mem_fiber.mp hd).2.2
    rw [contribution]
    exact dite_eq_right fun he => hn (mem_filter.mpr
      ⟨mem_choices.mpr ⟨hS D he.1 he.2.1,he.1,he.2.1⟩,hs.symm⟩)

theorem coefficient_choices (q : ℝ) (hS : Covers m H Y S) (d : ℕ) :
    coefficient g η q Y d = ∑ D ∈ choices m H S Y, contribution g η q Y d D := by
  simp only [coefficient,layer_choices g η q hS]
  apply HasSum.tsum_eq
  exact hasSum_sum fun D _ => hasSum_ite_eq (size D) (contribution g η q Y d D)

def selected (q : ℝ) (x : Pair F u r) (i : ↥(choices m H S Y)) : Space F u r Y :=
  let hi := (mem_choices.mp i.property).2
  cast (congrArg (Space F u r) hi.2) (merge g η hi.1.1 q (fun _ => x))

theorem contribution_eval (q : ℝ) (x : Pair F u r) (i : ↥(choices m H S Y)) (d : ℕ) :
    contribution g η q Y d i.val (fun _ => ((0:ℝ),x)) =
      if d = i.val.card then selected g η q x i else 0 := by
  have hi := (mem_choices.mp i.property).2
  by_cases hd : d = i.val.card
  · subst d
    have ht : Matches m H Y i.val.card i.val := ⟨hi.1,hi.2,rfl⟩
    rw [ite_eq_left rfl,contribution,dite_eq_left ht]
    suffices ∀ Z (e : output m i.val = Z),
        term g η hi.1.1 q e rfl (fun _ => ((0:ℝ),x)) =
          cast (congrArg (Space F u r) e) (merge g η hi.1.1 q (fun _ => x)) from
      this Y hi.2
    rintro Z rfl
    rfl
  rw [ite_eq_right hd,contribution,dite_eq_right (show ¬ Matches m H Y d i.val from
    fun hh => hd hh.2.2.symm)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
