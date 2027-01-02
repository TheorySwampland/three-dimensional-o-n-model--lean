module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Route
import Mathlib.Tactic.Linarith

/-! A translated radius measured at the native spacing survives every empty ascent. Linked additions cost their actual number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}

set_option maxHeartbeats 1100000

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (tile_dist index_mem center)
open Precision.Circuit.Prune.Display (step)
open Acceleration.Register (width_real Geometry size support mem_support)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (attached_linked output_bound)
open Fair (SlotIndex degree)
open Translation.Packet (packets mem_packets outside)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output)
local notation "β" => (width m:ℝ)

variable {v x y : Site} {B R : ℝ} {p : Marked} {T : Finset (Finset Site)}
    {U : ℕ → Finset Site} {L : Finset SlotIndex}

def extent (m j : ℕ) (v x : Site) :=
  ‖embed x - (step m j).val • embed v‖

def Bounded (m j : ℕ) (v : Site) (S : Finset Site) (B : ℝ) :=
  ∀ x ∈ S, extent m j v x ≤ B

theorem Bounded.raise (h : Bounded m j v S B) (he : B ≤ R) :
    Bounded m j v S R := fun x hx => (h x hx).trans he

theorem scale_extent (m j : ℕ) (v x : Site) :
    (width m:ℝ) * extent m (j+1) v x =
      ‖embed (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m x) - (step m j).val • embed v‖ := by
  rw [extent,← norm_smul_of_nonneg (width_real m).le,smul_sub,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,
    map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  change ‖(width m:ℝ) • embed x - (width m:ℝ) • (((width m:ℝ)⁻¹)^(j+1) • embed v)‖ = _
  rw [pow_succ',mul_smul,smul_inv_smul₀ (width_real _).ne']
  rfl

theorem parent_extent (x y v : Site) :
    β * extent m (j+1) v y ≤ dist x (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m y) + extent m j v x := by
  rw [scale_extent,dist_eq_norm,← embed_norm,map_sub,norm_sub_rev (embed x),extent]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem child_extent (x y v : Site) :
    extent m j v x ≤ dist x (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m y) + β * extent m (j+1) v y := by
  rw [scale_extent,dist_eq_norm,← embed_norm,map_sub,extent]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem Bounded.up (h : Bounded m j v S B) (hb : 1 ≤ B) :
    Bounded m (j+1) v (S.image (index 0 m)) B := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  apply le_of_mul_le_mul_left _ (width_real m)
  refine (parent_extent (m := m) (j := j) x (index 0 m x) v).trans
    ((add_le_add (tile_dist (index_mem 0 m x)) (h x hx)).trans ?_)
  have he : β = 2*m+1 := by simp [width]
  linarith only [congrArg (fun b : ℝ => b*B) he,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m),Nat.cast_nonneg (α := ℝ) m]

theorem Bounded.links (h : Bounded m j v S B) (hw : Linked H S W) (hH : 0 ≤ H) :
    Bounded m j v (S ∪ W) (B + W.card*H) := by
  induction W using Finset.strongInductionOn generalizing S B with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl|hn
    · simpa using h
    obtain ⟨x,hx,y,hy,hd⟩ := hw W Subset.rfl hn
    simp at hy
    have he : Bounded m j v (insert x S) (B+H) := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · rw [← embed_norm,map_sub] at hd
        unfold extent
        rw [add_comm B H]
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hd (h y hy))
      exact (h _ hz).trans (le_add_of_nonneg_right hH)
    have hr := ih _ (erase_ssubset hx) he (hw.erase x)
    have hcard : (W.card:ℝ) = 1+(W.erase x).card := by
      rw [add_comm]
      exact_mod_cast (card_erase_add_one hx).symm
    rw [show insert x S ∪ W.erase x = S ∪ W by
      rw [insert_union,← union_insert,insert_erase hx]] at hr
    rwa [hcard,add_mul,one_mul,← add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
