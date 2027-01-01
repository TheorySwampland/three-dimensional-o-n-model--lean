module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Layer

/-! Choose any output site for the geometric enumeration. The
coefficient depends on the whole specified support and its actual
locations. The site is used only for enumeration. -/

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

set_option synthInstance.maxHeartbeats 140000 in
theorem layer_at (q : ℝ) {y : Site} (hy : y ∈ Y) (d s : ℕ) :
    layer g η q Y d s =
      ∑ p ∈ fiber m H y s, price p.1 • contribution g η q Y d p := by
  let I (z : Site) := (fiber m H z s).filter (Matches m H Y d)
  have hf (z : Site) :
      ∑ p ∈ fiber m H z s, price p.1 • contribution g η q Y d p =
        ∑ p ∈ I z, price p.1 • contribution g η q Y d p := by
    symm
    refine sum_subset (filter_subset _ _) fun p hp hn => ?_
    have ht : ¬ Matches m H Y d p := fun he => hn (mem_filter.mpr ⟨hp,he⟩)
    rw [contribution,dite_eq_right ht]
    exact ContinuousMultilinearMap.ext fun _ => smul_zero _
  have hm (z : Site) (hz : z ∈ Y) (p : Marked) :
      p ∈ I z ↔ size p.1 = s ∧ Matches m H Y d p := by
    unfold I
    rw [mem_filter,mem_fiber]
    refine ⟨fun h => ⟨h.1.2.2,h.2⟩,?_⟩
    rintro ⟨hs,ha⟩
    exact ⟨⟨ha.1,ha.2.1.symm ▸ hz,hs⟩,ha⟩
  rw [layer,hf (anchor Y),hf y]
  exact sum_congr (Finset.ext fun p =>
    (hm _ (Register.anchor_mem ⟨_,hy⟩) p).trans (hm _ hy p).symm) (fun _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
