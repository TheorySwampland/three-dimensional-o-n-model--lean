module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Ready

/-! Use the same weighted sequence through both parities. Replacing its initial value by the original rate map is now a single bounded operation in the drift ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Asymptotics Meet Selection.Path Selection.Path.Series Network
open Move Secant Ordinary
open scoped Topology

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {d : ℕ → X} {v : Family ℕ X X}
    {A : Family ℕ X (Table.Map (ℕ × (ι × ι)))}
    {U : ℕ → Family ℕ X (X →L[ℝ] (ι → ℝ))} {Q : X →L[ℝ] (ι → ℝ)}

local notation "cost₀" => ‖(Flow.matrix : Table.Map (ι × ι) →L[ℝ] (ι → ℝ) →L[ℝ] ι → ℝ)‖

set_option maxHeartbeats 1600000

theorem solution (hw : PositiveScale l w) (hk : k ≠ 0)
    (hv : BoundedCoeff l v) (hd : d =O[l] w) (hbase : ∀ s, origin (v s) = d s)
    (hc : ∀ s, ∃ L, ∀ i ≥ L, U i s = 0)
    (hU : Mild l U) (hU' : Mild l (fun i s => U i (s+1)))
    (hr : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (centeredError U d m n))
    (hs : ∀ n N b : ℕ, OnWindow l w k n N b (shiftError U v n))
    (hA : BoundedCoeff l A)
    (he : ∃ D P, Encodes (2*k) D P ∧ BoundedCoeff l P ∧
      Modulo l w v P (Move.read (Fold.advance (2*k)) P) ∧ Modulo l w v (D 0) A ∧
      Measured l w k (level_operator ι) D U)
    (h₀ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0))
    (hlim : Tendsto (fun n => origin (U 0 n)) l (𝓝 Q))
    {P₀ : Family ℕ X (Flow.Seq (X →L[ℝ] X))}
    (heval : Evaluates l w (derivative v) (period_power k) P₀) :
    BoundedCoeff l (U 0) ∧ BoundedCoeff l (fun s => U 0 (s+1)) ∧
      Translates l w d (U 0) (fun s => U 0 (s+1)) ∧
      Modulo l w v (U 0) (gather_update level_operator_norm update_summable A (U 0) P₀) := by
  obtain ⟨D,P,hP,hP₀,hP₁,hM,hm⟩ := he
  have hk' := mul_ne_zero two_ne_zero hk
  obtain ⟨V,hV,hb,hb',ht,hstep⟩ := insertion hw hk hv hd hc hU hU' hr hs
  obtain ⟨S,hS⟩ := pack_cut (2*k) hc
  have hS₀ := hS.priced hk' (hU _ (lag_rate_pos hk'))
  have hdec := Measured.modulo (D := D) (U := U) (k := k) (P := P) (S := S) (V := V)
    (c := cost₀) level_operator_norm update_summable hm hw hk hP hP₀ hP₁ hS hS₀ hV hb
  have heq := read_modulo (G := Flow.Update X (ι → ℝ))
    (Flow.gather («W» := X) (m := level_operator ι) (c := fun j => (1/2:ℝ)^j * cost₀)
      level_operator_norm update_summable) hw hM
  have hmixed : Modulo l w v (U 0)
      (gather (m := level_operator ι) (c := cost₀) level_operator_norm update_summable A (track k V 0)) :=
    hdec.trans (heq.left (ContinuousLinearMap.id ℝ (Flow.Update X (ι → ℝ)))
      (u := track k V 0) (bounded_linear _ hb))
  rw [← hV.initial] at hlim hmixed ⊢
  refine ⟨bounded_linear (Flow.Seq.eval 0) hb,bounded_linear (Flow.Seq.eval 0) hb',
    translate_read (Flow.Seq.eval 0) ht,?_⟩
  rw [← funext hbase] at hd ht
  exact Ordinary.update (D := fun _ => A) (S := V) (m := level_operator ι) (k := k)
    (X := X) (K := ι → ℝ) (P₀ := P₀) (c := cost₀)
    level_operator_norm update_summable hk hw hv hd h₀ hb hb' ht hlim heval hstep hA hmixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
