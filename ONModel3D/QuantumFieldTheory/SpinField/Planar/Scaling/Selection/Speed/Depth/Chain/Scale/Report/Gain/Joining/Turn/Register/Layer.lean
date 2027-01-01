module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Fiber

/-! Index the finite layer by an actual output and by the original
degree. Only the registration is averaged. -/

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

local notation "Input" => ℝ × Pair F u r

variable (v : Draw.Mark D)

def placementAt (hy : output m v = Y) :
    Support.Layout F u (r*(1/2+δ)) r r
      (fun i => Register.source m H D (site h i)) Y where
  center := (placement g h v).center
  scale := (placement g h v).scale
  small := (placement g h v).small
  period := (placement g h v).period
  inside := by subst Y; exact (placement g h v).inside
  apart := (placement g h v).apart

def mergeAt (q : ℝ) (hy : output m v = Y) :
    Pair F u r [×D.card]→L[ℝ] Space F u r Y :=
  (Bundle.extend F r g.room Y).compContinuousMultilinearMap
    (((placementAt g h v hy).product η g.protect g.small).compContinuousLinearMap
      (fun i => entry F u r q m H D (site h i)))

def term (q : ℝ) (hy : output m v = Y) (hd : D.card = d) :
    Input [×d]→L[ℝ] Space F u r Y := by
  subst d
  exact (mergeAt g η h v q hy).compContinuousLinearMap (fun _ => ContinuousLinearMap.snd ℝ _ _)

theorem term_bound (hq : 1 ≤ q) (hy : output m v = Y) (hd : D.card = d)
    (hs : 0 < size D) :
    ‖term g η h v q hy hd‖ ≤ Acceleration.Cluster.price q (overhead F η a m) (size D) d := by
  subst Y d
  change ‖(merge g η h v q).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.snd ℝ ℝ (Pair F u r))‖ ≤ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_snd_le ..))).trans (merge_bound g η h v hq hs)

theorem term_eval (q : ℝ) (x : Pair F u r) :
    term g η h v q (Y := output m v) (d := D.card) rfl rfl (fun _ => ((0:ℝ),x)) =
      merge g η h v q (fun _ => x) := rfl

def Matches (m : ℕ) (H : ℝ) (Y : Finset Site) (d : ℕ) (p : Marked) :=
  Draw.Cluster m H p.2 ∧ output m p.2 = Y ∧ p.1.card = d

def contribution (q : ℝ) (Y : Finset Site) (d : ℕ) (p : Marked) :
    Input [×d]→L[ℝ] Space F u r Y :=
  if hd : Matches m H Y d p then term g η hd.1.1 p.2 q hd.2.1 hd.2.2 else 0

def layer (q : ℝ) (Y : Finset Site) (d s : ℕ) : Input [×d]→L[ℝ] Space F u r Y :=
  ∑ p ∈ fiber m H (anchor Y) s, price p.1 • contribution g η q Y d p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
