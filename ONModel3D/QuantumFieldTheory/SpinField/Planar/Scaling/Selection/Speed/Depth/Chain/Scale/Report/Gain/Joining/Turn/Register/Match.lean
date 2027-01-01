module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Match

/-! The translated packet satisfies the same degree and matching
conditions, with its mark carried by the physical translation. -/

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

open Register (move_card)
open Network.Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (displace)

variable {z : Site} {Y₁ : Finset Site}
    {x : Pair F u r} (hx : x.1 ∈ Bundle.homogeneous F u r (q^2))
    (hx' : x.2 ∈ Bundle.flat Site (Mass F u))

theorem matches_move {v : Draw.Mark D} (e : Register.shift z Y = Y₁) :
    Matches m H Y₁ d (relabel (translate m z) ⟨D,v⟩) ↔ Matches m H Y d ⟨D,v⟩ := by
  subst Y₁
  rw [relabel_slide]
  simp only [Matches,Draw.Cluster,packet_move,output_slide,Register.connected_shift,
    move_card,(Register.shift_injective z).eq_iff]

theorem term_diag (v : Draw.Mark D) (x : Pair F u r) (q : ℝ) (he : output m v = Y)
    (hd : D.card = d) :
    term g η h v q he hd (fun _ => ((0:ℝ),x)) =
      cast (congrArg (Space F u r) he) (merge g η h v q (fun _ => x)) := by
  subst d Y
  rfl

include hx hx' in
theorem contribution_slide (e : Register.shift z Y = Y₁) (p : Marked) (d : ℕ) :
    contribution g η q Y₁ d (relabel (translate m z) p) (fun _ => ((0:ℝ),x)) =
      displace e (contribution g η q Y d p (fun _ => ((0:ℝ),x))) := by
  obtain ⟨D,v⟩ := p
  have he := matches_move (v := v) (m := m) (H := H) (d := d) e
  rw [relabel_slide] at he ⊢
  by_cases ht : Matches m H Y d ⟨D,v⟩
  · rw [contribution,contribution,dite_eq_left (he.mpr ht),dite_eq_left ht,term_diag,term_diag]
    rw [merge_slide g η ht.1.1 v hx hx']
    exact Acceleration.Cluster.cast_displace (output_slide m z v).symm e ht.2.1 (he.mpr ht).2.1 _
  rw [contribution,contribution,dite_eq_right (mt he.mp ht),dite_eq_right ht]
  exact (map_zero (displace e)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
