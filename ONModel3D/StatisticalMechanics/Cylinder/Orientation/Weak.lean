module

public import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Estimate
public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Law

/-! The raw two-layer weak limit gives the oriented joint law. The
compact comparison occurs at fixed finite support and fixed periods. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

open Filter MeasureTheory
open Mehler (Label)
open Reading (Full)
open Shape (widths)
open Excess (lower)
open Observe (cap)
open Temporal (record)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β ρ A δ : ℝ} {M r R : ℕ} [NeZero M]

attribute [local instance] Reading.borel_full

theorem of_weak (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ)
    (hm : 0 < spontaneousMagnetization N β) (hd : 0 < δ) (hu : δ < 1)
    (hr : 0 < r) (hR : 0 < R)
    (h : ∀ S : Finset Label, Tendsto (fun L : ℕ+ =>
      ProbabilityMeasure.map ⟨Shape.ensemble N L β ρ (spontaneousMagnetization N β) M (lower δ L),
        inferInstance⟩ (record (M := M) S (spontaneousMagnetization N β) A r))
        widths (𝓝 (Characteristic.law N S ρ hr hR))) :
    Gauge.Tilted N β ρ (spontaneousMagnetization N β) A r R M (lower δ) := by
  intro S f
  let m := spontaneousMagnetization N β
  let μ := fun L => Bias.tilt N L β M (Shape.field L ρ m (lower δ L))
  let ν := (Characteristic.law N S ρ hr hR).toMeasure
  have hw (g : Full N S →ᵇ ℝ) :
      Tendsto (fun L => ∫ σ, g (record S m A r σ) ∂μ L) widths (𝓝 (∫ w, g w ∂ν)) := by
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h S) g).congr fun L => ?_
    exact integral_map (Temporal.continuous_record N L S m A r M).measurable.aemeasurable
      g.continuous.measurable.aestronglyMeasurable
  have hv := hw (test hm f)
  unfold ν at hv
  rw [Characteristic.law_integral ρ hr hR] at hv
  simp only [test_embed] at hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hB := add_nonneg (norm_nonneg f) (norm_nonneg f)
  have hz := Observe.integral_cap hB (ν := ν) (Y := id) measurable_id (integrable_const 1)
  simp only [id_eq,mul_one] at hz
  obtain ⟨k,hk⟩ := (hz.eventually_lt_const (half_pos hε)).exists
  obtain ⟨η,hη,he⟩ := estimate N hm A r f k
  have hc := (hw (cap hB k)).add ((rare hN hβ hm hρ M r hd hu hη).mul_const (‖f‖ + ‖f‖))
  rw [zero_mul,add_zero] at hc
  filter_upwards [hc.eventually_lt_const hk,Metric.tendsto_nhds.mp hv _ (half_pos hε)]
    with L hL hL'
  have ha := (he L M (μ L)).trans_lt hL
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ha hL').trans_eq (add_halves ε))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
