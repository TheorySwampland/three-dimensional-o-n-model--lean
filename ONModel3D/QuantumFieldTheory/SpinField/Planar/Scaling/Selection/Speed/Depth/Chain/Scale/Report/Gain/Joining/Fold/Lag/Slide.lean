module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Tail
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.MeasuredLag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Movement

@[expose] public section
noncomputable section

/-! The logarithmic window may be chosen before the order of
recentering. Boundedness of the packed error handles larger lags. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Real (exp log)

variable {X E K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {P : Family ℕ X (Flow.Seq E)}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

def OnWindow (l : Filter ℕ) (w : ℕ → ℝ) (k n N b : ℕ) (f : ℕ → X → ℕ → E) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) i, i ≤ depth w b s →
    ‖f s x i‖ ≤ C * ‖w s ^ N * ‖x‖ ^ n‖ * exp (lag_rate k * i)

def AllLags (l : Filter ℕ) (w : ℕ → ℝ) (k n N : ℕ) (f : ℕ → X → ℕ → E) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) i,
    ‖f s x i‖ ≤ C * ‖w s ^ N * ‖x‖ ^ n‖ * exp (lag_rate k * i)

theorem extend_lags (hw : PositiveScale l w) (hk : k ≠ 0) (n N : ℕ) :
    ∀ᶠ b in atTop, ∀ {P : Family ℕ X (Flow.Seq E)} {f : ℕ → X → ℕ → E}, BoundedCoeff l P →
      (∀ s x i, unscale (longBlock k) i (P s n (fun _ => x)) = f s x i) →
      OnWindow l w k n N b f → AllLags l w k n N f := by
  filter_upwards [lag_tail (X := X) (E := E) hw hk n N] with b hb P f hp he hh
  obtain ⟨A,hA,h₁⟩ := hb hp
  obtain ⟨B,hB,h₂⟩ := hh
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂] with s ha hb x i
  rcases le_total (depth w b s) i with hi|hi
  · rw [← he]
    exact (ha x i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (Real.exp_pos _).le)
  exact (hb x i hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (Real.exp_pos _).le)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Recover translation in all lagged coordinates from one
logarithmic interval at each requested precision. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Real (exp log)

variable {X E K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {P : Family ℕ X (Flow.Seq E)}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

variable {d : ℕ → X}

def centeredError (V : ℕ → Family ℕ X (Flow.Column X K)) (d : ℕ → X)
    (m n s : ℕ) (x : X) (i : ℕ) :=
  V i (s+1) n (fun _ => x) - Move.rebase (V i) d m s n (fun _ => x)

theorem Packed.next_read (he : Packed k V S) (s n i : ℕ) (x : X) :
    unscale k i (S s n (fun _ => x)) = V i s n (fun _ => x) :=
  congrArg (fun p => p s n (fun _ => x)) (he.plain i)

theorem Packed.centered (he : Packed (longBlock k) V S) (hw : PositiveScale l w)
    (hk : k ≠ 0) (hd : Tendsto d l (𝓝 0)) (hs : BoundedCoeff l S)
    (hn : BoundedCoeff l (fun s => S (s+1)))
    (h : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (centeredError V d m n))
    (n N : ℕ) : ∀ᶠ m in atTop, AllLags l w k n N (centeredError V d m n) := by
  obtain ⟨b,hb⟩ := (extend_lags (X := X) (E := Flow.Column X K) hw hk n N).exists
  filter_upwards [h n N b] with m hm
  refine hb (bounded_sub hn (Move.rebase_bound hs hd m)) ?_ hm
  intro s x i
  change unscale (longBlock k) i
    (S (s+1) n (fun _ => x) - Move.rebase S d m s n (fun _ => x)) = _
  rw [map_sub,he.next_read,he.read_rebase]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Only the right action on a lagged column moves at an adjacent
visit. Its transfer is bounded in the reserve sequence norm. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Real (exp log)

variable {X E K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {P : Family ℕ X (Flow.Seq E)}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

variable {v : Family ℕ X X}

def shiftError (V : ℕ → Family ℕ X (Flow.Column X K)) (v : Family ℕ X X)
    (n s : ℕ) (x : X) (i : ℕ) :=
  V i s n (fun _ => x) -
    (Move.transfer (fun t => V (i+1) (t+1)) v ⋄ (Series.identity ℕ X X + derivative v))
      s n (fun _ => x)

theorem Packed.shifted (he : Packed (longBlock k) V S) (hw : PositiveScale l w)
    (hk : k ≠ 0) (hv : BoundedCoeff l v) (hs : BoundedCoeff l S)
    (hn : BoundedCoeff l (fun s => S (s+1)))
    (h : ∀ n N b : ℕ, OnWindow l w k n N b (shiftError V v n))
    (n N : ℕ) : AllLags l w k n N (shiftError V v n) := by
  obtain ⟨b,hb⟩ := (extend_lags (X := X) (E := Flow.Column X K) hw hk n N).exists
  have hd := (eval_step (K := K) (w := w) (bounded_deriv hv)).bounded
  have ht := Move.transfer_bound (bounded_linear (advance (longBlock k)) hn) hv
  refine hb (bounded_sub hs (Secant.apply_bounded hd ht)) ?_ (h n N b)
  intro s x i
  change unscale (longBlock k) i (S s n (fun _ => x) -
    Series.apply (step (derivative v))
      (Move.transfer (Move.read (advance (longBlock k)) (fun t => S (t+1))) v)
        s n (fun _ => x)) = _
  rw [map_sub,he.next_read,he.turn (longBlock_ne hk)]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
