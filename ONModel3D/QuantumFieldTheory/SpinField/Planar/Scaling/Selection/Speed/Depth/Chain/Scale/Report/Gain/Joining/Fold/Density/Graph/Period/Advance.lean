module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Advance the future samples in their natural order. The fixed-order identity gives exact agreement on every logarithmic window. A second discount controls the omitted coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Finset Filter Asymptotics Meet Selection.Path Selection.Path.Series Network
open Lag
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Lag.Align (Through)
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p : Family ℕ X Y} {d : ℕ → X}
    {l : Filter ℕ} {w J : ℕ → ℝ}

open Lag.Ordinary (Encodes Light)
open Move

variable {k : ℕ} {D : ℕ → Family ℕ X Y} {P : Family ℕ X (Flow.Seq Y)}

def jump (D : ℕ → Family ℕ X Y) (v : Family ℕ X X) (n s : ℕ) (x : X) (i : ℕ) :=
  D (i+1) s n (fun _ => x) - Move.transfer (fun t => D i (t+1)) v s n (fun _ => x)

theorem Forward.jump (hf : Forward l w J R v) (hw : PositiveScale l w)
    (hJ : Depth.Common l w J) (hn : (fun s => w (s+1)) =O[l] w)
    (p : Family ℕ X Y) (k n N b : ℕ) :
    OnWindow l w k n N b (Period.jump (lagCut w J (future R p)) v n) := by
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [hf.same hw hJ p n,shared hw hJ hn b 1,
    lagCut_pair hw hJ hn b 1 (future R p)] with s hs hi hc x i h
  have he := hs i (by omega) (by omega) n le_rfl
  rw [Period.jump,Move.transfer,(hc (i+1) (by omega)).1,(hc i (by omega)).2,he,
    sub_self,norm_zero,zero_mul,zero_mul]

theorem all_jump (he : Encodes (longBlock k) D P) (hw : PositiveScale l w)
    (hk : k ≠ 0) (hv : BoundedCoeff l v) (hp : BoundedCoeff l P)
    (hn : BoundedCoeff l (fun s => P (s+1)))
    (h : ∀ n N b : ℕ, OnWindow l w k n N b (jump D v n))
    (n N : ℕ) : AllLags l w k n N (jump D v n) := by
  obtain ⟨b,hb⟩ := (extend_lags (X := X) (E := Y) hw hk n N).exists
  have ht := Move.transfer_bound hn hv
  refine hb (bounded_sub (bounded_linear (Fold.advance (longBlock k)) hp) ht) ?_ (h n N b)
  intro s x i
  change unscale (longBlock k) i (Fold.advance (longBlock k) (P s n (fun _ => x)) -
    Move.transfer (fun s => P (s+1)) v s n (fun _ => x)) = _
  rw [map_sub]
  change Move.read (unscale (longBlock k) i) (Move.read (Fold.advance (longBlock k)) P)
      s n (fun _ => x) -
    Move.read (unscale (longBlock k) i) (Move.transfer _ v) s n (fun _ => x) = _
  rw [(he.advance (longBlock_ne hk)).plain,read_transfer,he.next.plain]
  rfl

theorem close_jump (he : Encodes k D P) (hk : k ≠ 0)
    (h : ∀ n N, AllLags l w k n N (jump D v n)) :
    Close l w (Move.read (Fold.advance k) P) (Move.transfer (fun s => P (s+1)) v) := by
  intro n N
  obtain ⟨C,hC,h₀⟩ := h n N
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine uniform_lag k (mul_nonneg hC two_pos.le) ?_
  filter_upwards [hl.eventually h₀] with z hz i
  have h₁ : unscale k i (Move.read (Fold.advance k) P z.1 n (fun _ => z.2)) =
      D (i+1) z.1 n (fun _ => z.2) :=
    congrArg (fun p => p z.1 n (fun _ => z.2)) ((he.advance hk).plain i)
  have h₂ : unscale k i (Move.transfer (fun s => P (s+1)) v z.1 n (fun _ => z.2)) =
      Move.transfer (fun t => D i (t+1)) v z.1 n (fun _ => z.2) := by
    change Move.read (unscale k i) (Move.transfer _ v) z.1 n (fun _ => z.2) = _
    rw [read_transfer,he.next.plain]
  rw [map_sub,h₁,h₂]
  exact (price_entry hk (mul_nonneg hC (norm_nonneg _)) (hz z.2 i)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
