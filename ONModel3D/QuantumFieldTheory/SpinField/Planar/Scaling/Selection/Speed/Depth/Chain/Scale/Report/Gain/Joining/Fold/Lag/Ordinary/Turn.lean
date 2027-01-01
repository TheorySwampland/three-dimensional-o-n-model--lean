module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Pack
import Mathlib.Tactic.Ring

/-! Rebase and transfer every lag simultaneously. This takes the drift ideal only once on the whole discounted axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology Ring

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {k : ℕ} {v : Family ℕ X X} {P : Family ℕ X (Flow.Seq E)}
    {D : ℕ → Family ℕ X E} {d : ℕ → X}

def centered (D : ℕ → Family ℕ X E) (d : ℕ → X) (m n s : ℕ) (x : X) (i : ℕ) :=
  D i (s+1) n (fun _ => x) - Move.rebase (D i) d m s n (fun _ => x)

def moved (D : ℕ → Family ℕ X E) (v : Family ℕ X X) (n s : ℕ) (x : X) (i : ℕ) :=
  D i s n (fun _ => x) - Move.transfer (fun t => D (i+1) (t+1)) v s n (fun _ => x)

theorem Encodes.move (he : Encodes k D P) (hk : k ≠ 0)
    (h : ∀ n N, AllLags l w k n N (moved D v n)) :
    Close l w P (Move.transfer (Move.read (Fold.advance k) (fun s => P (s+1))) v) := by
  intro n N
  obtain ⟨C,hC,h₀⟩ := h n N
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine uniform_lag k (mul_nonneg hC two_pos.le) ?_
  filter_upwards [hl.eventually h₀] with z hz i
  have h₁ : unscale k i (P z.1 n (fun _ => z.2)) = D i z.1 n (fun _ => z.2) :=
    congrArg (fun p => p z.1 n (fun _ => z.2)) (he.plain i)
  have h₂ : unscale k i (Move.transfer (Move.read (Fold.advance k) (fun s => P (s+1))) v
      z.1 n (fun _ => z.2)) =
        Move.transfer (fun t => D (i+1) (t+1)) v z.1 n (fun _ => z.2) := by
    change Move.read (unscale k i) (Move.transfer _ v) z.1 n (fun _ => z.2) = _
    rw [read_transfer,(he.next.advance hk).plain i]
  rw [map_sub,h₁,h₂]
  exact (price_entry hk (mul_nonneg hC (norm_nonneg _)) (hz z.2 i)).trans_eq (by ring)

theorem Encodes.translates (he : Encodes k D P) (hk : k ≠ 0)
    (h : ∀ n N, ∀ᶠ m in atTop, AllLags l w k n N (centered D d m n)) :
    Translates l w d P (fun s => P (s+1)) := by
  intro n N
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  filter_upwards [h n N] with m hm
  obtain ⟨C,hC,h₀⟩ := hm
  refine uniform_lag k (mul_nonneg hC two_pos.le) ?_
  filter_upwards [hl.eventually h₀] with z hz i
  have h₁ : unscale k i (P (z.1+1) n (fun _ => z.2)) = D i (z.1+1) n (fun _ => z.2) :=
    congrArg (fun p => p (z.1+1) n (fun _ => z.2)) (he.plain i)
  rw [map_sub,h₁,he.rebase]
  exact (price_entry hk (mul_nonneg hC (norm_nonneg _)) (hz z.2 i)).trans_eq (by ring)

theorem Encodes.periodic [CompleteSpace E] (he : Encodes k D P)
    (hk : k ≠ 0) (hw : PositiveScale l w)
    (hv : BoundedCoeff l v) (hbase : ∀ s, origin (v s) = d s)
    (hd : d =O[l] w) (hp : BoundedCoeff l P) (hn : BoundedCoeff l (fun s => P (s+1)))
    (hr : ∀ n N, ∀ᶠ m in atTop, AllLags l w k n N (centered D d m n))
    (hs : ∀ n N, AllLags l w k n N (moved D v n)) :
    Modulo l w v P (Move.read (Fold.advance k) P) := by
  have ht := translate_read (Fold.advance k) (he.translates hk hr)
  have h₀ : (fun s => origin (v s)) = d := funext hbase
  rw [← h₀] at hd ht
  exact ((he.move hk hs).modulo v).trans (ht.transfer_modulo
    (bounded_linear _ hp) (bounded_linear _ hn) hv hd hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
