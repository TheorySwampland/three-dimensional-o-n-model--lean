module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Turn

/-! Promote each finite-window ordinary comparison to the entire discounted response. Both endpoints use their own measured cutoffs. -/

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

theorem Encodes.all_centered (he : Encodes (longBlock k) D P) (hw : PositiveScale l w)
    (hk : k ≠ 0) (hd : Tendsto d l (𝓝 0)) (hp : BoundedCoeff l P)
    (hn : BoundedCoeff l (fun s => P (s+1)))
    (h : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (centered D d m n))
    (n N : ℕ) : ∀ᶠ m in atTop, AllLags l w k n N (centered D d m n) := by
  obtain ⟨b,hb⟩ := (extend_lags (X := X) (E := E) hw hk n N).exists
  filter_upwards [h n N b] with m hm
  refine hb (bounded_sub hn (Move.rebase_bound hp hd m)) ?_ hm
  intro s x i
  change unscale (longBlock k) i
    (P (s+1) n (fun _ => x) - Move.rebase P d m s n (fun _ => x)) = _
  have h₁ : unscale (longBlock k) i (P (s+1) n (fun _ => x)) =
      D i (s+1) n (fun _ => x) := congrArg (fun p => p (s+1) n (fun _ => x)) (he.plain i)
  rw [map_sub,h₁,he.rebase]
  rfl

theorem Encodes.all_moved (he : Encodes (longBlock k) D P) (hw : PositiveScale l w)
    (hk : k ≠ 0) (hv : BoundedCoeff l v) (hp : BoundedCoeff l P)
    (hn : BoundedCoeff l (fun s => P (s+1)))
    (h : ∀ n N b : ℕ, OnWindow l w k n N b (moved D v n))
    (n N : ℕ) : AllLags l w k n N (moved D v n) := by
  obtain ⟨b,hb⟩ := (extend_lags (X := X) (E := E) hw hk n N).exists
  have ht := Move.transfer_bound (bounded_linear (Fold.advance (longBlock k)) hn) hv
  refine hb (bounded_sub hp ht) ?_ (h n N b)
  intro s x i
  change unscale (longBlock k) i (P s n (fun _ => x) -
    Move.transfer (Move.read (Fold.advance (longBlock k)) (fun s => P (s+1))) v
      s n (fun _ => x)) = _
  rw [map_sub]
  change Move.read (unscale (longBlock k) i) P s n (fun _ => x) -
    Move.read (unscale (longBlock k) i) (Move.transfer _ v) s n (fun _ => x) = _
  rw [he.plain,read_transfer,(he.next.advance (longBlock_ne hk)).plain]
  rfl

def Light (l : Filter ℕ) (D : ℕ → Family ℕ X E) : Prop :=
  ∀ ε > (0:ℝ), ∀ n, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i, ‖D i s n‖ ≤ C * Real.exp (ε*i)

theorem periodic [CompleteSpace E] (hw : PositiveScale l w) (hk : k ≠ 0)
    (hv : BoundedCoeff l v) (hbase : ∀ s, origin (v s) = d s)
    (hd : d =O[l] w) (hc : ∀ s, ∃ L, ∀ i ≥ L, D i s = 0)
    (hD : Light l D) (hD' : Light l (fun i s => D i (s+1)))
    (hr : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (centered D d m n))
    (hs : ∀ n N b : ℕ, OnWindow l w k n N b (moved D v n)) :
    ∃ P, Encodes k D P ∧ BoundedCoeff l P ∧
      Modulo l w v P (Move.read (Fold.advance k) P) := by
  obtain ⟨P,he⟩ := encode k hc
  obtain ⟨S,hS⟩ := encode (longBlock k) hc
  have ht := longBlock_ne hk
  have hp := hS.bounded ht (hD _ (lag_rate_pos ht))
  have hn := hS.next.bounded ht (hD' _ (lag_rate_pos ht))
  have hb := he.bounded hk (hD _ (lag_rate_pos hk))
  exact ⟨P,he,hb,he.periodic hk hw hv hbase hd hb
    (he.next.bounded hk (hD' _ (lag_rate_pos hk)))
    (hS.all_centered hw hk (hd.trans_tendsto hw.zero) hp hn hr)
    (hS.all_moved hw hk hv hp hn hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
