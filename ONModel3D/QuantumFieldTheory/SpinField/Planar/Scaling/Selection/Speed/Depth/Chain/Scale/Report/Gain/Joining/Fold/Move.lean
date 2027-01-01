module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Select

@[expose] public section
noncomputable section

/-! Extract an undiscounted lag only for a fixed coordinate.
For a norm estimate the discount stays inside the supremum,
independently of the lag. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def unscale (k i : ℕ) : Flow.Seq E →L[ℝ] E :=
  (discount k i)⁻¹ • Flow.Seq.eval i

theorem unscale_apply (k i : ℕ) (z : Flow.Seq E) :
    unscale k i z = (discount k i)⁻¹ • z i := rfl

theorem Packed.plain (he : Packed k V S) (i : ℕ) :
    Move.read (unscale k i) S = V i := by
  funext s n
  ext1 x
  change unscale k i (S s n x) = _
  rw [unscale_apply,he s n x i,smul_smul,inv_mul_cancel₀ (discount_pos k i).ne',one_smul]

theorem uniform_lag {g : Filter I} {p : I → Flow.Seq E} {q : I → ℝ}
    (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ t in g, ∀ i, discount k i * ‖unscale k i (p t)‖ ≤ C * ‖q t‖) :
    p =O[g] q := by
  refine IsBigO.of_bound C ?_
  filter_upwards [h] with t ht
  refine Flow.Seq.norm_le (mul_nonneg hC (norm_nonneg _)) fun i => ?_
  have hi := ht i
  rw [unscale_apply,norm_smul_of_nonneg (inv_nonneg.mpr (discount_pos k i).le),← mul_assoc,
    mul_inv_cancel₀ (discount_pos k i).ne',one_mul] at hi
  exact hi


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! For each degree and accuracy choose a single truncation
order, then compare all lagged columns at the actual displacement.
The result is a translation in the bounded sequence norm. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

variable {d : ℕ → X}

theorem Packed.read_rebase (he : Packed k V S) (i m s n : ℕ) (x : X) :
    unscale k i (Move.rebase S d m s n (fun _ => x)) = Move.rebase (V i) d m s n (fun _ => x) := by
  rw [← he.plain i]
  simp only [Move.read,Move.rebase,FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.changeOriginSeries,_root_.sum_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply,map_sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem Packed.translated (he : Packed k V S)
    (h : ∀ n N : ℕ, ∀ᶠ m in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x : X, ∀ i,
      discount k i * ‖V i (s+1) n (fun _ => x) - Move.rebase (V i) d m s n (fun _ => x)‖ ≤
        C * ‖w s ^ N * ‖x‖ ^ n‖) :
    Translates l w d S (fun s => S (s+1)) := by
  intro n N
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  filter_upwards [h n N] with m hm
  obtain ⟨C,hC,hs⟩ := hm
  refine uniform_lag k hC ?_
  filter_upwards [hl.eventually hs] with z hz i
  have hp : unscale k i (S (z.1+1) n (fun _ => z.2)) =
      V i (z.1+1) n (fun _ => z.2) :=
    congrArg (fun p => p (z.1+1) n (fun _ => z.2)) (he.plain i)
  rw [map_sub,hp,he.read_rebase]
  exact hz z.2 i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Reading one lag commutes with the actual change of base.
For a diagonal coefficient the right action on the sequences
is the composition with the derivative of the letter step. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

open Finset

theorem diagonal_step (k i : ℕ) (A : Family ℕ X (X →L[ℝ] X))
    (S : Family ℕ X (Flow.Seq (Flow.Column X K))) (s n : ℕ) (x : X) :
    unscale k i (Series.apply (step A) S s n (fun _ => x)) =
      (Move.read (unscale k i) S ⋄ (Series.identity ℕ X X + A)) s n (fun _ => x) := by
  rw [Series.apply,Series.diag,map_sum,chain,Series.diag,← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  rfl

theorem Packed.turn (he : Packed k V S) (hk : k ≠ 0)
    (A : Family ℕ X (X →L[ℝ] X)) (u : Family ℕ X X) (s n i : ℕ) (x : X) :
    unscale k i (Series.apply (step A)
      (Move.transfer (Move.read (advance k) (fun t => S (t+1))) u) s n (fun _ => x)) =
      (Move.transfer (fun t => V (i+1) (t+1)) u ⋄ (Series.identity ℕ X X + A))
        s n (fun _ => x) := by
  rw [diagonal_step,read_transfer,(he.next.lag hk).plain]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! A single quality threshold for all measured lags controls
the translated derivative identity in sequence norm. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

variable {A : Family ℕ X (X →L[ℝ] X)} {u : Family ℕ X X}

theorem Packed.close (he : Packed k V S) (hk : k ≠ 0)
    (h : ∀ n N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x : X, ∀ i,
      discount k i * ‖V i s n (fun _ => x) -
        (Move.transfer (fun t => V (i+1) (t+1)) u ⋄ (Series.identity ℕ X X + A))
          s n (fun _ => x)‖ ≤ C * ‖w s ^ N * ‖x‖ ^ n‖) :
    Close l w S (Series.apply (step A)
      (Move.transfer (Move.read (advance k) (fun t => S (t+1))) u)) := by
  intro n N
  obtain ⟨C,hC,hs⟩ := h n N
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine uniform_lag k hC ?_
  filter_upwards [hl.eventually hs] with z hz i
  have hp : unscale k i (S z.1 n (fun _ => z.2)) = V i z.1 n (fun _ => z.2) :=
    congrArg (fun p => p z.1 n (fun _ => z.2)) (he.plain i)
  rw [map_sub,hp,he.turn hk]
  exact hz z.2 i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
