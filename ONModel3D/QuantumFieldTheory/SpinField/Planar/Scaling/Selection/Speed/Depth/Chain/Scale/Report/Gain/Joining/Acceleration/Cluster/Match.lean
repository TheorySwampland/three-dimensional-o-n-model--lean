module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Expansion

/-! The tests for a packet to contribute have the same
truth values at the two supports. -/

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
open Register (move_card isolated_move)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (displace)
variable {z : Site} {X' Y' : Finset Site}

variable {x : Pair F u r} (hx : x.1 ∈ Bundle.homogeneous F u r (q^2))
    (hx' : x.2 ∈ Bundle.flat Site (Mass F u))
open Register (fiber)
variable {Y₁ : Finset Site}

theorem matches_move (e : Register.shift z Y = Y₁) :
    Matches m H Y₁ d (Register.move m z D) ↔ Matches m H Y d D := by
  subst Y₁
  rw [Matches,Matches,Register.cluster_move,move_card]
  exact and_congr_right fun hc => by
    rw [hc.1.output_move,(Register.shift_injective z).eq_iff]

theorem cast_displace (e : Register.shift z X = X') (f : Register.shift z Y = Y') (j : X = Y) (k : X' = Y')
    (u₀ : Space F u r X) :
    cast (congrArg (Space F u r) k) (displace e u₀) =
      displace f (cast (congrArg (Space F u r) j) u₀) := by
  subst Y Y'
  rfl

theorem term_diag (x : Pair F u r) (q : ℝ) (he : output m D = Y) (hd : D.card = d) :
    term g η h q he hd (fun _ => ((0:ℝ),x)) =
      cast (congrArg (Space F u r) he) (merge g η h q (fun _ => x)) := by
  subst d Y
  rfl

include hx hx' in
theorem contribution_slide (e : Register.shift z Y = Y₁) (D : Finset (Finset Site)) (d : ℕ) :
    contribution g η q Y₁ d (Register.move m z D) (fun _ => ((0:ℝ),x)) =
      displace e (contribution g η q Y d D (fun _ => ((0:ℝ),x))) := by
  by_cases ht : Matches m H Y d D
  · rw [contribution,contribution,dite_eq_left ((matches_move e).mpr ht),dite_eq_left ht,
      term_diag,term_diag,merge_slide g η ht.1.1 hx hx']
    exact cast_displace (ht.1.1.output_move m z).symm e ht.2.1 ((matches_move e).mpr ht).2.1 _
  rw [contribution,contribution,dite_eq_right (mt (matches_move e).mp ht),dite_eq_right ht]
  exact (map_zero (displace e)).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
