module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Arms

/-! Return the column at zero lag to the period equation. The paired measurement is used only at the stage where negative ordinary levels still matter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology Ring

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {d : ℕ → X} {v : Family ℕ X X}
    {D : ℕ → Family ℕ X (Table.Map (ℕ × (ι × ι)))}
    {U : ℕ → Family ℕ X (X →L[ℝ] (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (X →L[ℝ] (ι → ℝ)))}

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
theorem insertion (hw : PositiveScale l w) (hk : k ≠ 0)
    (hv : BoundedCoeff l v) (hd : d =O[l] w)
    (hc : ∀ s, ∃ L, ∀ i ≥ L, U i s = 0)
    (hU : Mild l U) (hU' : Mild l (fun i s => U i (s+1)))
    (hr : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (centeredError U d m n))
    (hs : ∀ n N b : ℕ, OnWindow l w k n N b (shiftError U v n)) :
    ∃ S, Packed k U S ∧ BoundedCoeff l S ∧ BoundedCoeff l (fun n => S (n+1)) ∧
      Translates l w d S (fun n => S (n+1)) ∧
      Close l w S (Series.apply (Fold.step (derivative v))
        (Move.transfer (Move.read (advance k) (fun n => S (n+1))) v)) := by
  obtain ⟨P,hP⟩ := pack_cut (longBlock k) hc
  have ht := longBlock_ne hk
  have hp := hP.priced ht (hU _ (lag_rate_pos ht))
  have hn := hP.next.priced ht (hU' _ (lag_rate_pos ht))
  obtain ⟨S,he⟩ := pack_cut k hc
  exact ⟨S,he,he.priced hk (hU _ (lag_rate_pos hk)),he.next.priced hk (hU' _ (lag_rate_pos hk)),
    he.priced_rebase hk (hP.centered hw hk (hd.trans_tendsto hw.zero) hp hn hr),
    he.priced_close hk (hP.shifted hw hk hv hp hn hs)⟩

variable [CompleteSpace X] {Q : X →L[ℝ] (ι → ℝ)}

set_option maxHeartbeats 900000 in
theorem solution (hw : PositiveScale l w) (hk : k ≠ 0)
    (hv : BoundedCoeff l v) (hd : d =O[l] w) (hbase : ∀ s, origin (v s) = d s)
    (hc : ∀ s, ∃ L, ∀ i ≥ L, U i s = 0)
    (hU : Mild l U) (hU' : Mild l (fun i s => U i (s+1)))
    (hr : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (centeredError U d m n))
    (hs : ∀ n N b : ℕ, OnWindow l w k n N b (shiftError U v n))
    (hc' : ∀ s, ∃ L, ∀ i ≥ L, D i s = 0)
    (hD : Light l D) (hD' : Light l (fun i s => D i (s+1)))
    (hr' : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w (2*k) n N b (centered D d m n))
    (hs' : ∀ n N b : ℕ, OnWindow l w (2*k) n N b (moved D v n))
    (he : Measured l w k (level_operator ι) D U)
    (h₀ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0))
    (hlim : Tendsto (fun n => origin (U 0 n)) l (𝓝 Q))
    {P₀ : Family ℕ X (Flow.Seq (X →L[ℝ] X))}
    (heval : Evaluates l w (derivative v) (period_power k) P₀) :
    BoundedCoeff l (U 0) ∧ BoundedCoeff l (fun s => U 0 (s+1)) ∧
      Translates l w d (U 0) (fun s => U 0 (s+1)) ∧
      Modulo l w v (U 0) (gather_update level_operator_norm update_summable (D 0) (U 0) P₀) := by
  have hk' := mul_ne_zero two_ne_zero hk
  obtain ⟨V,hV,hb,hb',ht,hstep⟩ := insertion hw hk hv hd hc hU hU' hr hs
  obtain ⟨P,hP,hP₀,hP₁⟩ := periodic hw hk' hv hbase hd hc' hD hD' hr' hs'
  obtain ⟨S,hS⟩ := pack_cut (2*k) hc
  have hS₀ := hS.priced hk' (hU _ (lag_rate_pos hk'))
  have hdec := Measured.modulo (D := D) (U := U) (k := k) (P := P) (S := S) (V := V) (c := ‖(Flow.matrix : Table.Map (ι × ι) →L[ℝ] (ι → ℝ) →L[ℝ] ι → ℝ)‖)
    level_operator_norm update_summable he hw hk hP hP₀ hP₁ hS hS₀ hV hb
  have hp : BoundedCoeff l (D 0) := by rw [← hP.initial]; exact bounded_linear _ hP₀
  rw [← hV.initial] at hlim hdec ⊢
  refine ⟨bounded_linear (Flow.Seq.eval 0) hb,bounded_linear (Flow.Seq.eval 0) hb',
    translate_read (Flow.Seq.eval 0) ht,?_⟩
  rw [← (funext hbase)] at hd ht
  exact Ordinary.update (D := D) (S := V) (m := level_operator ι) (k := k)
    (X := X) (K := ι → ℝ) (P₀ := P₀)
    (c := ‖(Flow.matrix : Table.Map (ι × ι) →L[ℝ] (ι → ℝ) →L[ℝ] ι → ℝ)‖)
    level_operator_norm update_summable hk hw hv hd h₀ hb hb' ht hlim heval hstep hp hdec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
