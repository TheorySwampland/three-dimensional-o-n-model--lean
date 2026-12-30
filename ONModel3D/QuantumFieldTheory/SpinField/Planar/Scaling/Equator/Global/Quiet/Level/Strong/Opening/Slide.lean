module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Chart
import Mathlib.Tactic.Linarith

/-! The condition is bounded. The two other displaced regions may
reach infinity, so move their bounded exteriors in the reverse order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set
open Refined.Cell (Seam)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K b w h ε : ℝ} {D T A B : Set ℂ} {d φ : ℂ → ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

namespace Chart

variable (c : Chart M d φ K b)
include c

theorem given_nested :
    Nested (Ioo (-b) 0) (-(8*b)) (-(4*b))
      (fun s w => sides (inset d (-s)) φ (-w)) where
  bounded _ hs _ _ := c.bounded.subset
    (inter_subset_left.trans (inset_anti d (neg_nonneg.mpr hs.2.le)))
  opened _ _ _ _ := sides_open (inset_open c.depth.continuous _) c.cut.continuous
  point _ hs _ hw := by
    obtain ⟨z,hd,hφ⟩ := c.inside
    exact ⟨z,show _ < d z by linarith only [hs.1,hd],show _ < |φ z| by linarith only [hw.1,hφ]⟩
  mono _ _ _ _ _ _ h _ hz := ⟨hz.1,(neg_le_neg h).trans_lt hz.2⟩
  inside r _ s _ hrs u _ v _ huv z hz := by
    have hi : closure (sides (inset d (-r)) φ (-u)) ⊆
        {z | -r ≤ d z} ∩ {z | -u ≤ |φ z|} :=
      closure_minimal (fun x h => ⟨(show -r < d x from h.1).le,(show -u < |φ x| from h.2).le⟩)
        ((isClosed_le continuous_const c.depth.continuous).inter
          (isClosed_le continuous_const c.cut.continuous.abs))
    exact ⟨(neg_lt_neg hrs).trans_le (hi hz).1,(neg_lt_neg huv).trans_le (hi hz).2⟩

private theorem exterior_bound {E : Set ℂ} {s : ℝ} (hs : s ∈ Ioo 0 b)
    (he : ∀ z, 120*b < |φ z| → 0 < shifted d φ b s z → z ∈ E) :
    Bornology.IsBounded (exterior E) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨K,fun z hz => c.near z (le_of_not_gt ?_)⟩
  intro h
  have ht := h.trans_le (le_abs_self _)
  apply hz
  refine subset_closure (he z ht (sub_pos.mpr (lt_max_of_lt_right ?_)))
  linarith only [hs.1,hs.2,ht]

private theorem exterior_point {E : Set ℂ} {s : ℝ} (hs : s ∈ Ioo 0 b)
    (he : ∀ z ∈ E, 0 < shifted d φ b s z) : (exterior E).Nonempty := by
  obtain ⟨z,hd,hφ⟩ := c.outside
  have hi : closure E ⊆ {z | s ≤ total d φ b z} :=
    closure_minimal (fun _ hz => (sub_pos.mp (he _ hz)).le)
      (isClosed_le continuous_const (lip_total c.depth c.cut).continuous)
  have hu : total d φ b z ≤ 0 := max_le hd (sub_nonpos.mpr hφ.le)
  exact ⟨z,fun h => hs.1.not_ge ((hi h).trans hu)⟩

theorem rest_nested :
    Nested (Ioo 0 b) (4*b) (8*b)
      (fun s w => exterior (rest (shifted d φ b s) (fun z => |φ z|) w)) where
  bounded _ hs _ hw := c.exterior_bound hs fun _ h hd =>
    ⟨hd,by linarith only [c.pos,hw.2,h]⟩
  opened _ _ _ _ := exterior_open _
  point _ hs _ _ := c.exterior_point hs fun _ hz => hz.1
  mono _ _ := by
    intro u _ v _ huv
    exact exterior_mono (fun _ hz => ⟨hz.1,huv.trans_lt hz.2⟩)
  inside r _ s _ hrs u _ v _ huv := by
    have hf := c.cut.continuous.abs
    have ht := (lip_total (b := b) c.depth c.cut).continuous
    refine exterior_inside (rest_open (ht.sub continuous_const) hf _) ?_
    have hi : closure (rest (shifted d φ b s) (fun z => |φ z|) v) ⊆
        {z | s ≤ total d φ b z} ∩ {z | v ≤ |φ z|} :=
      closure_minimal (fun _ h => ⟨(sub_pos.mp h.1).le,h.2.le⟩)
        ((isClosed_le continuous_const ht).inter (isClosed_le continuous_const hf))
    exact fun _ hz => ⟨sub_pos.mpr (hrs.trans_le (hi hz).1),huv.trans_le (hi hz).2⟩

theorem unread_nested :
    Nested (Ioo 0 b) (-(8*b)) (-(4*b))
      (fun s w => exterior (unread (shifted d φ b s) (fun z => |φ z|) b (-w) (50*b+s))) where
  bounded _ hs _ _ := c.exterior_bound hs fun _ h hd =>
    ⟨hd,.inr (.inl (by linarith only [hs.1,hs.2,h]))⟩
  opened _ _ _ _ := exterior_open _
  point _ hs _ _ := c.exterior_point hs fun _ hz => hz.1
  mono _ _ := by
    intro u _ v _ huv
    refine exterior_mono fun _ hz => ⟨hz.1,hz.2.imp (fun h => h.trans_le (neg_le_neg huv)) id⟩
  inside r _ s _ hrs u _ v _ huv := by
    have hf := c.cut.continuous.abs
    have ht := (lip_total (b := b) c.depth c.cut).continuous
    refine exterior_inside (unread_open (ht.sub continuous_const) hf _ _ _) ?_
    have hi : closure (unread (shifted d φ b s) (fun z => |φ z|) b (-v) (50*b+s)) ⊆
        {z | s ≤ total d φ b z} ∩ ({z | |φ z| ≤ -v} ∪
          ({z | 50*b+s ≤ |φ z|} ∪ {z | 8*b ≤ shifted d φ b s z})) := by
      refine closure_minimal ?_ ((isClosed_le continuous_const ht).inter
        ((isClosed_le hf continuous_const).union ((isClosed_le continuous_const hf).union
          (isClosed_le continuous_const (ht.sub continuous_const)))))
      rintro _ ⟨hp,h⟩
      exact ⟨(sub_pos.mp hp).le,h.imp (fun h => h.le) (fun h => h.imp (fun a => a.le) fun a => a.le)⟩
    intro z hz
    obtain ⟨hp,h⟩ := hi hz
    refine ⟨sub_pos.mpr (hrs.trans_le hp),?_⟩
    rcases h with h|h|h
    · exact .inl (lt_of_le_of_lt h (neg_lt_neg huv))
    · exact .inr (.inl ((add_lt_add_right hrs _).trans_le h))
    exact .inr (.inr (lt_of_le_of_lt h (sub_lt_sub_left hrs _)))

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
