module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Orbit
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Support
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Radius

/-! Almost surely on the product of angle and sample, all terminal amplitudes are positive. This avoids any nonvanishing hypothesis for an entire orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

theorem ae_centers (E : Type) [Fintype E] :
    ∀ᵐ C : Center E → ℂ, ∀ l, 0 < ‖C l‖ := by
  have h : ∀ᵐ z : ℂ, 0 < ‖z‖ :=
    Normal.norm_preserving.quasiMeasurePreserving.ae Normal.radial_pos
  exact ae_all_iff.mpr fun l =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Center E => (volume : Measure ℂ)) l).ae h

variable [Fintype V] [Fintype E] {s : ℝ} {ν : Measure (Snapshot N V E)}

theorem ae_amp : ∀ᵐ q ∂G.pool, Leaf.Pos (G.amp q true) := by
  have hC : ∀ᵐ q ∂Stream.reference N V E, ∀ l, 0 < ‖q.2 l‖ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_centers E)
  rw [G.pool_eq]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Projection.ae_A_reference G,hC] with q hA hc
  intro i
  rw [Rotation.amp_eq]
  exact mul_pos (hA _ _) (hc _)

theorem ae_amp_turn (hν : ν ≪ G.snap s) (θ : ℝ) :
    ∀ᵐ x ∂ν, Leaf.Pos (G.amp (turn G θ x.1) true) := by
  have h : ∀ᵐ y ∂G.snap s, Leaf.Pos (G.amp y.1 true) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_amp G)
  exact hν.ae_le ((Rotation.snapshot_preserving G θ s).quasiMeasurePreserving.ae h)

omit [Fintype V] in
theorem amp_open :
    IsOpen {p : ℝ × Snapshot N V E | Leaf.Pos (G.amp (turn G p.1 p.2.1) true)} := by
  have hh : Continuous (fun p : ℝ × Snapshot N V E => turn G p.1 p.2.1) :=
    (Rotation.continuous_snapshot G).fst
  simp only [Leaf.Pos, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp ((Flow.continuous_amp G).comp hh))

theorem ae_amp_prod [IsFiniteMeasure ν] (hν : ν ≪ G.snap s) (μ : Measure ℝ) :
    ∀ᵐ p ∂μ.prod ν, Leaf.Pos (G.amp (turn G p.1 p.2.1) true) :=
  (Measure.ae_prod_iff_ae_ae (amp_open G).measurableSet).mpr
    (ae_of_all _ (ae_amp_turn G hν))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
