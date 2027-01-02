module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Radius

/-! Choose a translated center for the original pins and all surviving graph inputs, including the empty-pin case. -/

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

open StatisticalMechanics (move)
open Translation.Reversal.Direct (domain domain_zero)
open Translation.Packet (grid seedRegister)
open Translation.Attach (starts)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

variable {E : Finset Site} {n : ℕ}

theorem add_anchor (hS : S ⊆ domain m N 1) (hs : S ⊆ StatisticalMechanics.move v (Translation.window n)) :
    ∃ (z : Site) (E : Finset Site), S ⊆ E ∧ E.card ≤ S.card+1 ∧ E.Nonempty ∧
      E ⊆ domain m N 1 ∧ E ⊆ StatisticalMechanics.move z (Translation.window n) := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · refine ⟨0,{0},empty_subset _,by simp,singleton_nonempty _,?_,?_⟩
    · rw [domain_zero,singleton_subset_iff]
      exact Critical.mem_box_norm.mpr (by rw [norm_zero]; exact Nat.cast_nonneg _)
    rw [singleton_subset_iff,Translation.window,mem_move_box,sub_self,norm_zero]
    exact Nat.cast_nonneg _
  exact ⟨v,S,Subset.rfl,Nat.le_succ _,hn,hS,hs⟩

def diameter (m : ℕ) (H : ℝ) (n : ℕ) (W : Finset Site) (L : Finset SlotIndex) :=
  (width m:ℝ) * (2^n + 3 + W.card*H + degree L*H + 2)

theorem Delivered.diameter_bound (h : Delivered m H (domain m N) N (S ∪ W) L)
    (g : Geometry m H r u δ)
    (hw : W ∈ starts (grid (domain m N 1) g.positive.le) (seedRegister m S) (domain m N 1))
    (he : S ⊆ E) (hne : E.Nonempty) (hd : E ⊆ domain m N 1)
    (hs : E ⊆ StatisticalMechanics.move v (Translation.window n)) :
    Confined m v (insert (0,S ∪ W) L) (diameter m H n W L) := by
  have hi (x : Site) (hx : x ∈ E) : ‖x-v‖ ≤ (2:ℝ)^n := by
    simpa only [Translation.radius,Nat.cast_pow,Nat.cast_ofNat] using
      (mem_move_box _ _ _).mp (hs hx)
  have h₀ : Bounded m 0 v S ((2:ℝ)^n+3) := by
    intro x hx
    simp only [extent,step,pow_zero,one_smul,← map_sub,embed_norm]
    exact (hi x (he hx)).trans (le_add_of_nonneg_right (by norm_num))
  have h₁ := h₀.links (seed_linked _ hw) g.positive.le
  have h₂ : (1:ℝ) ≤ 2^n + 3 + W.card*H :=
    (one_le_pow₀ one_le_two).trans ((le_add_of_nonneg_right (by norm_num)).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.positive.le)))
  obtain ⟨x,hx⟩ := hne
  have ht := (top_radius (m := m) (N := N) (v := v) ⟨x,hd hx,hi x hx⟩).raise
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg W.card) g.positive.le))
  intro i hid
  rcases mem_insert.mp hid with rfl|hid
  · refine h₁.raise ?_
    have hb : 1 ≤ β := by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
    unfold diameter
    refine (le_mul_of_one_le_left (zero_le_one.trans h₂) hb).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) g.positive.le)).trans
      (le_add_of_nonneg_right zero_le_two)) (width_real m).le
  exact (h.confined g h₁ h₂ ht) i hid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
