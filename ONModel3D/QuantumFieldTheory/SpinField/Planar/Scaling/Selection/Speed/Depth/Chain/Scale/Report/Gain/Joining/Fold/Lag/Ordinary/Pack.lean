module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Copies
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Refine

/-! Keep the entire shifted ordinary response in one bounded sequence. The rebase and successive transfer use one displacement and one truncation order for all lags. -/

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

def Encodes (k : ℕ) (D : ℕ → Family ℕ X E)
    (P : Family ℕ X (Flow.Seq E)) : Prop :=
  ∀ s n x i, P s n x i = discount k i • D i s n x

theorem encode (k : ℕ) (h : ∀ s, ∃ L, ∀ i ≥ L, D i s = 0) :
    ∃ P, Encodes k D P := by
  have hex (s n : ℕ) : ∃ A : X [×n]→L[ℝ] Flow.Seq E,
      ∀ x i, A x i = discount k i • D i s n x := by
    obtain ⟨L,hL⟩ := h s
    let p (i : ℕ) := discount k i • D i s n
    refine Flow.Seq.assemble p (C := ∑ i ∈ range L, ‖p i‖) ?_
    intro i
    by_cases hi : i < L
    · exact single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr hi)
    have hz : p i = 0 := by simp [p,hL i (le_of_not_gt hi)]
    rw [hz,norm_zero]
    exact sum_nonneg fun _ _ => norm_nonneg _
  choose A hA using hex
  exact ⟨A,hA⟩

theorem Encodes.initial (he : Encodes k D P) :
    Move.read (Flow.Seq.eval 0) P = D 0 := by
  funext s n
  ext1 x
  change P s n x 0 = _
  rw [he s n x 0,discount,Nat.zero_div,pow_zero,one_smul]

theorem Encodes.plain (he : Encodes k D P) (i : ℕ) :
    Move.read (unscale k i) P = D i := by
  funext s n
  ext1 x
  change unscale k i (P s n x) = _
  rw [unscale_apply,he s n x i,smul_smul,inv_mul_cancel₀ (discount_pos k i).ne',one_smul]

theorem Encodes.next (he : Encodes k D P) :
    Encodes k (fun i s => D i (s+1)) (fun s => P (s+1)) :=
  fun s => he (s+1)

theorem Encodes.bounded (he : Encodes k D P) (hk : k ≠ 0)
    (h : ∀ n, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i,
      ‖D i s n‖ ≤ C * Real.exp (lag_rate k * i)) :
    BoundedCoeff l P := by
  intro n
  obtain ⟨C,hC,ht⟩ := h n
  refine IsBigO.of_bound (C*2) ?_
  filter_upwards [ht] with s hs
  rw [norm_one,mul_one]
  refine Flow.Seq.assemble_bound (mul_nonneg hC two_pos.le) fun x i => ?_
  rw [he s n x i,norm_smul_of_nonneg (discount_pos k i).le]
  refine (mul_le_mul_of_nonneg_left ((D i s n).le_opNorm x) (discount_pos k i).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price_entry hk hC (hs i))
    (prod_nonneg fun _ _ => norm_nonneg _)

theorem Encodes.advance (he : Encodes k D P) (hk : k ≠ 0) :
    Encodes k (fun i => D (i+1)) (Move.read (Fold.advance k) P) := by
  intro s n x i
  change Fold.advance k (P s n x) i = _
  rw [advance_apply,he s n x,smul_smul,gain_discount hk]

theorem Encodes.rebase (he : Encodes k D P) (i m s n : ℕ) (x : X) :
    unscale k i (Move.rebase P d m s n (fun _ => x)) = Move.rebase (D i) d m s n (fun _ => x) := by
  rw [← he.plain i]
  simp only [Move.read,Move.rebase,FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.changeOriginSeries,_root_.sum_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply,map_sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
