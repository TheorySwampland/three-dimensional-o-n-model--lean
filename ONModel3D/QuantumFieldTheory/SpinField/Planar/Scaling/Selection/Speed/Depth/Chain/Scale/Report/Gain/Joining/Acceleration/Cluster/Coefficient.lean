module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Merge
import Mathlib.Tactic.Positivity

/-! Group every compatible packet by its number of active
supports, its total size and the specified parent support.
The integer size is auxiliary and is summed over later. -/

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
local notation "Input" => ℝ × Pair F u r

def term (q : ℝ) (hy : output m D = Y) (hd : D.card = d) :
    Input [×d]→L[ℝ] Space F u r Y := by
  subst Y d
  exact (merge g η h q).compContinuousLinearMap (fun _ => ContinuousLinearMap.snd ℝ _ _)

theorem term_bound (hq : 1 ≤ q) (hy : output m D = Y) (hd : D.card = d)
    (hs : 0 < size D) :
    ‖term g η h q hy hd‖ ≤ price q (overhead F η a m) (size D) d := by
  subst Y d
  change ‖(merge g η h q).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.snd ℝ ℝ (Pair F u r))‖ ≤ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_snd_le ..))).trans (merge_bound g η h hq hs)

theorem term_eval (q : ℝ) (x : Pair F u r) :
    term g η h q (Y := output m D) (d := D.card) rfl rfl (fun _ => ((0:ℝ),x)) =
      merge g η h q (fun _ => x) := rfl

def Matches (m : ℕ) (H : ℝ) (Y : Finset Site) (d : ℕ) (D : Finset (Finset Site)) :=
  Register.Cluster m H D ∧ output m D = Y ∧ D.card = d

def contribution (q : ℝ) (Y : Finset Site) (d : ℕ) (D : Finset (Finset Site)) :
    Input [×d]→L[ℝ] Space F u r Y :=
  if hd : Matches m H Y d D then term g η hd.1.1 q hd.2.1 hd.2.2 else 0

def layer (q : ℝ) (Y : Finset Site) (d s : ℕ) : Input [×d]→L[ℝ] Space F u r Y :=
  ∑ D ∈ fiber m H (anchor Y) s, contribution g η q Y d D

theorem positive_size (h : Register.Cluster m H D) : 0 < size D := by
  rw [← h.1.support_card]
  exact card_pos.mpr h.input.1

theorem positive_degree (h : Register.Cluster m H D) : 0 < D.card := by
  obtain ⟨y,hy⟩ := h.2.1
  obtain ⟨X,hX,_⟩ := Register.mem_output.mp hy
  exact card_pos.mpr ⟨X,hX⟩

theorem layer_zero (q : ℝ) (Y : Finset Site) (s : ℕ) : layer g η q Y 0 s = 0 := by
  refine sum_eq_zero fun D hd => ?_
  exact dite_eq_right fun hm => (positive_degree (Register.mem_fiber.mp hd).1).ne' hm.2.2


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
