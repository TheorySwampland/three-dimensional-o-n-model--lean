module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Arrival

/-! Converting the two posterior terms to actual channel values
preserves the same pins in all the scalar covariances. -/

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

def connected (F G : SpinSpace → ℝ) (p : Data I K) :=
  A.value g S (fun σ => F σ * G σ) p - A.value g S F p * A.value g S G p

def restored (F : SpinSpace → ℝ) (p : Data I K) (η : SpinSpace) :=
  F (splice S η p.1)

def root (i : L) := coord (B.color i) (B.atSite i)

variable {F G : (I → Spin 2) → ℝ}

omit [Fintype I] [Fintype K] in
theorem restored_cont (hf : Continuous F) (p : Data I K) :
    Continuous (restored S F p) :=
  hf.comp ((NonGaussian.Bridge.Prediction.continuous_splice S).comp
    (continuous_id.prodMk continuous_const))

omit [Fintype K] in
theorem restored_meas (hf : Continuous F) :
    Measurable (Function.uncurry (restored (K := K) S F)) :=
  hf.measurable.comp ((NonGaussian.Bridge.Prediction.continuous_splice S).measurable.comp
    (measurable_snd.prodMk measurable_fst.fst))

omit [Fintype I] [DecidableEq I] in
theorem root_cont (i : L) : Continuous (root B i) := coord_cont _ _

theorem connected_bounded (hf : Continuous F) (hg : Continuous G) :
    Bounded (connected A g S F G) := by
  have hv {X : SpinSpace → ℝ} (hx : Continuous X) : Bounded (A.value g S X) := by
    obtain ⟨D,hD⟩ := compact_bound hx
    exact A.value_bounded g S hx hD
  exact (hv (hf.fun_mul hg)).sub ((hv hf).mul (hv hg))

theorem connected_prior (p : Data I K) :
    covariance (A.family g S p).toMeasure (restored S F p) (restored S G p) =
      connected A g S F G p := rfl

theorem connected_after (p : Data I K) (q : Sample SpinSpace L) :
    cov (A.family g S p) (B.test S p) (restored S F p) (restored S G p) q =
      connected (A.join B) g S F G (arrive B S p q) := by
  rw [cov]
  have hu (X : SpinSpace → ℝ) :
      mean (A.family g S p) (B.test S p) (restored S X p) q =
        (A.join B).value g S X (arrive B S p q) :=
    A.successive B g S p.1 p.2 X q
  rw [show restored S F p * restored S G p =
    restored S (fun σ => F σ * G σ) p from rfl, hu,hu,hu]
  rfl

theorem residual (p : Data I K) :
    remainder (A.family g S p) (B.test S p) (restored S F p) (restored S G p) =
      predict A B g S (connected (A.join B) g S F G) p := by
  unfold remainder predict
  simp_rw [connected_after]

omit [Fintype I] [Fintype K] in
theorem scale_test (p : Data I K) (t : ℝ) :
    scale (B.test S p) t = (B.scale (Real.sqrt t)).test S p := by
  funext i η
  exact (mul_assoc _ _ _).symm

theorem scale_cov (p : Data I K) (q : Sample SpinSpace L) (t : ℝ) (i : L) :
    cov (A.family g S p) (scale (B.test S p) t) (restored S F p) (B.test S p i) q =
      B.amp i * connected (A.join (B.scale (Real.sqrt t))) g S F (root B i)
        (arrive (B.scale (Real.sqrt t)) S p q) := by
  rw [show B.test S p i = (fun η => B.amp i * restored S (root B i) p η) from rfl,
    cov_const_mul_right,scale_test,connected_after]

theorem connected_comm (F G : SpinSpace → ℝ) (p : Data I K) :
    connected A g S F G p = connected A g S G F p := by
  unfold connected
  rw [mul_comm (A.value g S F p)]
  simp_rw [mul_comm (F _) (G _)]

theorem contributions (p : Data I K) (t : ℝ) (i : L) :
    response (A.family g S p) (scale (B.test S p) t) (restored S F p)
      (restored S G p) (B.test S p i) =
      (B.amp i)^2 * predict A (B.scale (Real.sqrt t)) g S (fun z =>
        connected (A.join (B.scale (Real.sqrt t))) g S (root B i) F z *
        connected (A.join (B.scale (Real.sqrt t))) g S (root B i) G z) p := by
  unfold response predict
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [scale_cov,scale_cov,connected_comm _ _ _ F (root B i),
    connected_comm _ _ _ G (root B i),mul_mul_mul_comm,← sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
