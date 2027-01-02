module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Interior

/-! Differentiate the whole finite-domain coefficient table in its norm, at a strict intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

variable {a b : Wide}

open Real (exp)

theorem forecast_zero (T : Reading W) (b : Wide) : forecast T b 0 = T b 0 := by
  rw [forecast,tsum_eq_single 0,pow_zero,one_smul]
  intro i hi
  rw [zero_pow hi,zero_smul]

theorem forecast_derivative
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), Summable fun n => ‖t^n • T b n‖) :
    HasDerivAt (forecast T b) (T b 1) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ (Table.Map W) :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (T b n)
  have he (n : ℕ) : p.coeff n = T b n := by simp [p,FormalMultilinearSeries.coeff]
  have hp : HasFPowerSeriesAt (forecast T b) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hs] with t ht
    simp only [he,zero_add]
    exact ht.of_norm.hasSum
  rw [← he 1]
  exact hp.hasDerivAt

theorem finite_derivative (hd : D.closed) (f : Table.Map W)
    (ha : η.val < a.val) (hm : a.val < b.val) (hb : b.val < θ.val) :
    HasDerivAt (forecast (D.finite f) b) (D.finite f b 1) 0 :=
  forecast_derivative ((forward_small a b B).mono fun _ ht => finite_summable hd f ha hm hb ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
