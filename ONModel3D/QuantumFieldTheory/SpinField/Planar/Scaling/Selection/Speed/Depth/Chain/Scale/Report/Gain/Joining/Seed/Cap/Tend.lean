module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Lowest

/-! Put the threshold record and the unshifted outer product on
the same sample. This uses stationarity before any limit is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

theorem translate_integral (hν : IsFreeBoundaryState betaChi ν)
    {Y : Ω → ℝ} (hy : Measurable Y) {f : Ω → Field 2} (hf : Measurable f)
    (m L : ℕ) (v : Site) (u : ℕ → Cut) (q : Row j) :
    (∫ σ in atom u j f q, Y (Extract.reverse m L v σ) ∂ν.toMeasure) =
      ∫ σ, flag u q (f (Seed.Reading.shift m L v σ)) * Y σ ∂ν.toMeasure := by
  have hs : MeasurePreserving (Seed.Reading.shift m L v) ν.toMeasure ν.toMeasure :=
    Carrier.shift_preserving hν _
  have hm := (hy.comp (show Measurable (Extract.reverse m L v) from
    (StatisticalMechanics.continuous_shift _).measurable)).indicator (Planar.Recovery.Cell.measurable_atom u j hf q)
  have he := integral_map (μ := ν.toMeasure) hs.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hs.map_eq,integral_indicator (Planar.Recovery.Cell.measurable_atom u j hf q)] at he
  refine he.trans (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [Set.indicator,atom,Set.mem_ofPred_eq,Function.comp_apply,Extract.reverse_shift,flag]
  rw [ite_mul,one_mul,zero_mul]

theorem cap_integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {Y : Ω → ℝ} (hy : Measurable Y) (m L R : ℕ) (v : Site) (u : ℕ → Cut)
    (q : Row j) (Δ : ℝ) :
    (∫ σ in atom u j (Planar.Recovery.Strong.Mesh.field S (zoom (axialUnit hν) Δ R) (Meet.Restart.mesh (combine R L))) q,
        Y (Extract.reverse m L v σ) ∂ν.toMeasure) =
      ∫ σ, flag u q (center Δ m R v (Planar.Recovery.Strong.Mesh.field S (axialUnit hν) (Meet.Restart.mesh L) σ)) *
        Y σ ∂ν.toMeasure := by
  rw [translate_integral (f := Planar.Recovery.Strong.Mesh.field S (zoom (axialUnit hν) Δ R)
    (Meet.Restart.mesh (combine R L))) hν hy ((lattice_scaled hS (zoom (axialUnit hν) Δ R) (Meet.Restart.mesh (combine R L))).1)]
  simp_rw [full hS]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! The chosen cap units preserve the very same normalized
limiting field along the physical visit axis. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Translation.Placement (continuous_shrink)

theorem zoom_tend {j : ℕ → ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hΔ : Stress.ConformalLaw Q Δ)
    (ht : Tendsto (fun i => ν.map (Translation.Placement.sample hν S m L (j i))) atTop (𝓝 (normalizedLaw Q)))
    (R : ℕ) :
    Tendsto (fun i => law ν S (zoom (axialUnit hν) Δ R)
      (Meet.Restart.mesh (combine R (Chain.radius m L (j i))))) atTop (𝓝 (normalizedLaw Q)) := by
  have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht (continuous_shrink Δ R)
  have hm : (normalizedLaw Q).map (shrink Δ R) = normalizedLaw Q :=
    ProbabilityMeasure.toMeasure_injective (Joining.Experiment.Reading.preserving hΔ R).map_eq
  rw [hm] at he
  refine he.congr' (.of_forall fun i => ?_)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [law,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_shrink Δ _).measurable (show Measurable
    (Translation.Placement.sample hν S m L (j i)) from (lattice_scaled hS _ _).1)]
  exact congrArg (fun f => ν.toMeasure.map f) (funext fun σ => (zoom_eq hS σ).symm)

theorem axis_tend {j : ℕ → ℕ} {p : RealTest} {c : Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hΔ : Stress.ConformalLaw Q Δ)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hj : Tendsto j atTop (Chain.axis ν S p Q m L)) (R : ℕ) :
    Tendsto (fun i => law ν S (zoom (axialUnit hν) Δ R)
      (Meet.Restart.mesh (combine R (Chain.radius m L (j i))))) atTop (𝓝 (normalizedLaw Q)) := by
  have ht := (Chain.on_axis hν hS hp hQ hc hm L).comp hj
  rw [Chain.joint_eq hν hS hp hQ hc] at ht
  exact zoom_tend hν hS hΔ (Carrier.Spin.Joint.normalized hν hS hp hQ ht) R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
