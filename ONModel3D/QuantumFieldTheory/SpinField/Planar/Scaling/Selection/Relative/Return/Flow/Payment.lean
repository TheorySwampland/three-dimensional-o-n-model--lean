module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Connected

/-! Each arriving label pays its own precision times the absolute
product of the two covariances computed under the extended law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

variable {F G : (I → Spin 2) → ℝ} {w : Data I K → ℝ} {H : ℝ}

def amount (w : Data I K → ℝ) (F G : SpinSpace → ℝ) :=
  ∫ p, |w p * connected A g S F G p| ∂(A.joint g S).toMeasure

def charge (w : Data I K → ℝ) (F G : SpinSpace → ℝ) (t : ℝ) (i : L) :=
  let P := A.join (B.scale (Real.sqrt t))
  ∫ p, |w (before p) * (connected P g S (root B i) F p *
    connected P g S (root B i) G p)| ∂(P.joint g S).toMeasure

private theorem price (hw : Bounded w) (hf : Continuous F) (hg : Continuous G)
    (t : ℝ) (i : L) :
    (∫ p, |w p * response (A.family g S p) (scale (B.test S p) t)
        (restored S F p) (restored S G p) (B.test S p i)| ∂(A.joint g S).toMeasure) ≤
      (B.amp i)^2 * charge A B g S w F G t i := by
  let U := B.scale (Real.sqrt t)
  let P := A.join U
  have h := predict_contract A U g S hw
    ((connected_bounded P g S (root_cont B i) hf).mul (connected_bounded P g S (root_cont B i) hg))
  simp_rw [contributions, mul_left_comm (w _) ((B.amp i)^2),abs_mul ((B.amp i)^2),
    abs_of_nonneg (sq_nonneg (B.amp i)),integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem payment (hw : Bounded w) (hf : Continuous F) (hg : Continuous G)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, (B.amp i)^2 * charge A B g S w F G t i) ≤ H) :
    amount A g S w F G ≤ amount (A.join B) g S (w ∘ before) F G + H := by
  obtain ⟨D,hD⟩ := B.test_bounded (K := K) S
  obtain ⟨X,hX⟩ := compact_bound hf
  obtain ⟨Y,hY⟩ := compact_bound hg
  obtain ⟨M,hM⟩ := hw.bound
  have hi := average (A.joint g S).toMeasure (A.measurable_family g S)
    (A := B.test S) (fun p => B.scalar_cont S p.1) (restored_cont S hf)
    (restored_cont S hg) (B.measurable_test S) (restored_meas S hf) (restored_meas S hg)
    hw.meas hM hD (B := X) (C := Y) (fun _ _ => hX _) (fun _ _ => hY _)
    (H := H) fun t ht =>
      (Finset.sum_le_sum (fun i _ => price A B g S hw hf hg t i)).trans (h t ht)
  simp_rw [connected_prior,residual] at hi
  let d := connected A g S F G
  let e := connected (A.join B) g S F G
  let f := predict A B g S e
  have hd : Bounded d := connected_bounded A g S hf hg
  have he : Bounded e := connected_bounded (A.join B) g S hf hg
  have hr := predict_contract A B g S hw he
  have hf' : Bounded f := predict_bounded A B g S he
  have hj := (hw.mul hf').abs.integrable (A.joint g S).toMeasure
  have hk := (hw.mul (hd.sub hf')).abs.integrable (A.joint g S).toMeasure
  refine le_trans ?_ (add_le_add hr hi)
  rw [← integral_add hj hk]
  refine integral_mono ((hw.mul hd).abs.integrable _) (hj.add hk) fun p => ?_
  change |w p * d p| ≤ |w p * f p| + |w p * (d p - f p)|
  rw [mul_sub,add_comm]
  exact (le_of_eq (congrArg abs (sub_add_cancel (w p * d p) (w p * f p)).symm)).trans
    (abs_add_le _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
