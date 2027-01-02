module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Terminal
import Mathlib.Tactic.NormNum

/-! Select a scale for all terminal measurements on the actual descendant boxes before fixing the support budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Filter Finset Metric
open Acceleration.Register (Geometry)
open Packet (capacity)
open Normalize (Restores)
open Real (log)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A]
    {m q : ℕ} {H r u δ C D κ : ℝ}

def CanPrepare (A : Type) [MeasurableSpace A] (m : ℕ) (H C D κ : ℝ) (q : ℕ) (s : ℝ) :=
  2*capacity H*tariff m H C κ*s ≤ 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ Z : Tilt A, Z.zone = box (Joining.Experiment.reach m (q*n) 1) →
    ∀ t ∈ ball (0:ℂ) s, ∀ G : ℂ → Finset Site → ℂ, G t ∅ = 1 →
      Terminal m H (domain m (q*n)) (q*n) G t C D →
      ∀ g, Restores Z.zone t G g →
        Prepared m H (domain m (q*n)) (q*n) Z t g C D κ (log 2/4)

theorem finite_preparation (geo : Geometry m H r u δ)
    (hC : 0 < C) (hD : 0 < D) (hκ : 0 < κ) (hq : 0 < q) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, CanPrepare A m H C D κ q s := by
  obtain ⟨a,ha⟩ := cheap_near H m hC hD κ
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with s hs
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hc : log 2/4 ≤ log 2 := div_le_self hlog.le (by norm_num)
  have hq' : Tendsto (fun n : ℕ => q*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
  refine ⟨hs.2,?_⟩
  filter_upwards [hq'.eventually (prepare_terminal (A := A) geo hs.1 hκ hc (box 1).card)]
    with n hn Z hz t ht G hG hT g hg
  exact hn Z _ (plain hz) (by rw [domain_last]) t ht G hG g hg hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
