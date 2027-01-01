module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table

/-! Sum the common Taylor expansion in the norm of measurable tables. Each coordinate is the original real-axis reading on the same open interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open MeasureTheory Network
open Translation (jet jet_series jet_le)
open Translation.Quadratic (zero_jet jet_slope)

variable {W : Type} [MeasurableSpace W] {B R : ℝ}
    {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}

variable {f : W → Curve r} {a : ℕ → Table.Map W}

theorem table_terms (hR : 0 < R) (ha : ∀ j, ‖a j‖ ≤ B / R^j)
    (hx : ‖x‖ < R) : Summable fun j => x^j • a j := by
  have ht : ‖x‖/R < 1 := (div_lt_one hR).mpr hx
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hR.le) ht).mul_left B)
    (fun j => ?_)
  rw [norm_smul,norm_pow,div_pow,← mul_div_assoc,mul_comm B,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ha j) (pow_nonneg (norm_nonneg _) _)

theorem table_analytic (hR : 0 < R) (ha : ∀ j, ‖a j‖ ≤ B / R^j) :
    AnalyticAt ℝ (fun x : ℝ => ∑' j, x^j • a j) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ (Table.Map W) :=
    fun j => ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (a j)
  have hp (j : ℕ) : p.coeff j = a j := by simp [p,FormalMultilinearSeries.coeff]
  refine ⟨p,hasFPowerSeriesAt_iff.mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with x hx
  simpa only [zero_add,hp] using (table_terms hR ha (show ‖x‖ < R by simpa using hx)).hasSum

theorem tables (hr : 0 < r) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hm : ∀ᶠ i in ℓ, Measurable fun w => read (u i) (f w))
    (hb : ∀ w, ∀ z ∈ domain r, ‖point z (f w)‖ ≤ B) :
    ∃ T : ℝ → Table.Map W, AnalyticAt ℝ T 0 ∧
      ∀ x : ℝ, |x| < r/2 → ∀ w : W, T x w = read x (f w) := by
  let R := r/2
  have hR : 0 < R := half_pos hr
  have hs : R < r := half_lt_self hr
  let g := fun w : W => (f w).val
  have hd (w : W) : DifferentiableOn ℂ (g w) (ball 0 r) :=
    (regular (f w)).differentiableOn
  have hc (j : ℕ) : Measurable fun w => jet (g w) j :=
    measurable_jet hu (fun w => regular (f w) 0 (mem_ball_self hr)) hm j
  have hp (j : ℕ) (w : W) : ‖jet (g w) j‖ ≤ |B| / R^j := by
    rw [Real.norm_eq_abs]
    exact jet_le (hd w) hR hs (fun z hz => (hb w z
      ((closedBall_subset_ball hs) (sphere_subset_closedBall hz))).trans (le_abs_self _)) j
  let a := fun j => Table.ofBound (fun w => jet (g w) j) (hc j) _ (hp j)
  have ha (j : ℕ) : ‖a j‖ ≤ |B| / R^j :=
    (Table.norm_le (div_nonneg (abs_nonneg _) (pow_nonneg hR.le j))).mpr (hp j)
  refine ⟨_,table_analytic hR ha,fun x hx w => ?_⟩
  have ht : ‖x‖ < R := by rwa [Real.norm_eq_abs]
  refine ((Table.eval w).hasSum (table_terms hR ha ht).hasSum).unique ?_
  refine (jet_series (hd w) (hx.trans hs)).congr_fun fun j => ?_
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
