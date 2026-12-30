module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Block

/-! Read separated tests of the whole lattice on a centered pair of
magnetic records. An arbitrary finite exterior set is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory Reference Carrier Reflect.Readout
open Meet.Restart Recovery.Smooth.Exterior
open StatisticalMechanics (mem_move)
open QFTInfra.Foundation
local notation "atSite" => StatisticalMechanics.move

/-- The inner and outer radii are expressed in magnetic units. -/
def Remote (μ : FieldLaw 2) (d c J : ℝ) : Prop :=
  ∀ {r t : ℕ} {X Y : Field 2 → ℝ}, (r:ℝ)+1 ≤ d^c*t →
    Measurable[information (core (1+(r:ℝ)))] X → Measurable[information (Recovery.Smooth.Exterior.outside t)] Y →
    (∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
    (∫ ω, X ω * Y ω ∂μ.toMeasure) ≤
      2 * (∫ ω, X ω ∂μ.toMeasure) * (∫ ω, Y ω ∂μ.toMeasure) + d^J

private theorem back (z : Site) (V : Finset Site) : atSite (-z) (atSite z V) ⊆ V := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
  change -z + (z + k) ∈ V
  rwa [neg_add_cancel_left]

private theorem back_disjoint {z : Site} {V W : Finset Site} (h : Disjoint V (atSite z W)) :
    Disjoint (atSite (-z) V) W := by
  refine Finset.disjoint_left.mpr fun i hi hw => ?_
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  apply Finset.disjoint_left.mp h hj
  change -z + j ∈ W at hw
  simpa only [add_neg_cancel_left] using (mem_move z _).mpr hw

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {U : Reader A} {μ : FieldLaw 2} {d c J : ℝ}

theorem Remote.center (h : Remote μ d c J) (hU : Tight U)
    {r t : ℕ} {V : Finset Site} {f g : (Site → A) → ℝ}
    (hf : Reads (box r) f) (hg : Reads V g) (hd : Disjoint V (box t))
    (hs : Disjoint (box r) V) (hr : (r:ℝ)+1 ≤ d^c*t) :
    expect (U.sensor.draw μ) (f*g) ≤
      2 * expect (U.sensor.draw μ) f * expect (U.sensor.draw μ) g + d^J := by
  rw [Joining.pair U.sensor μ hf hg hs,← value_mean U.sensor hf,← value_mean U.sensor hg]
  refine h hr (value_local hU hf ?_) (value_local hU hg ?_)
    (value_unit U.sensor hf) (value_unit U.sensor hg)
  · intro i hi x hx
    exact Ball.cells_inner (Set.Subset.refl (box r : Set Site))
      (Set.mem_iUnion₂.mpr ⟨i,hi,Metric.closedBall_subset_closedBall (by norm_num) hx⟩)
  intro i hi x hx
  exact Ball.cells_outer (Set.Subset.refl (box t : Set Site)ᶜ)
    (Set.mem_iUnion₂.mpr ⟨i,Finset.disjoint_left.mp hd hi,
      Metric.closedBall_subset_closedBall (by norm_num) hx⟩)

theorem separated_draw (h : Remote μ d c J) (hU : Tight U)
    (hp : Homogeneous (U.sensor.draw μ)) (hd : 0 < d) (hu : d ≤ 1) (hc : 0 < c) (hJ : 0 < J) :
    Separated (U.sensor.draw μ) d c J := by
  refine ⟨hd,hu,hc,hJ,?_⟩
  intro z r t V f g hf hg hv hr
  have hf' := (hf.shift (-z)).extend (back z (box r))
  have hg' := hg.shift (-z)
  have hv' := back_disjoint hv
  have hs := contained (z := 0) (r := r) (t := t) hd hu hc hr
    (show Disjoint (atSite (-z) V) (atSite 0 (box t)) by rwa [Reflect.Wall.zero_box])
  rw [Reflect.Wall.zero_box] at hs
  rw [← (hf.mul hg).expect_shift hp (-z),← hf.expect_shift hp (-z),← hg.expect_shift hp (-z)]
  exact h.center hU hf' hg' hv' hs hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
