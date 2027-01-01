module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Evaluate

/-! Both original microscopic integrals are analytic throughout the microscopic disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] (Z : Tilt A)

variable {s δ K : ℝ} {z : ℂ}
    {a : ℝ → ℂ} {p : Factor} {u v : ℝ → Finset Site → ℂ}
    {G L Q : ℂ → Finset Site → ℂ}

theorem extend {f g : ℂ → ℂ} (hs : 0 < s)
    (hf : ∀ t ∈ ball (0:ℂ) s, AnalyticAt ℂ f t)
    (hg : ∀ t ∈ ball (0:ℂ) s, AnalyticAt ℂ g t)
    (he : ∀ᶠ x : ℝ in 𝓝 0, f x = g x) :
    Set.EqOn f g (ball (0:ℂ) s) := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg
    (convex_ball (0:ℂ) s).isPreconnected (mem_ball_self hs)
    (Acceleration.Order.real_tendsto.frequently ?_)
  exact (he.filter_mono nhdsWithin_le_nhds).frequently

theorem raw_regular (hd : Z.Disk δ K) (hz : z ∈ ball (0:ℂ) δ) (w : Site → A) :
    AnalyticAt ℂ (Z.raw ∅ w) z :=
  Finset.analyticAt_fun_prod _ fun i _ =>
    analyticAt_const.add ((hd.smooth i _).analyticOnNhd isOpen_ball z hz)

variable [Fintype A] [Nonempty A]

theorem numerator_regular (F : Test A) (hd : Z.Disk δ K)
    (hz : z ∈ ball (0:ℂ) δ) :
    AnalyticAt ℂ (numerator Z F) z := by
  change AnalyticAt ℂ (fun t => ∑ x, (entries Z.base Z.zone x:ℂ) *
    (Attach.marked Z F x * Attach.sheet Z t Z.zone x)) z
  simp only [sheet_eq]
  exact analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul
    (analyticAt_const.mul (raw_regular Z hd hz _))

variable [MeasurableSingletonClass A]

theorem partition_regular (hd : Z.Disk δ K) (hz : z ∈ ball (0:ℂ) δ) :
    AnalyticAt ℂ Z.partition z := by
  rw [Tilt.partition,scan_eq Z.base (Z.raw_support ∅)]
  exact analyticAt_sum _ fun _ _ => analyticAt_const.mul (raw_regular Z hd hz _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
