module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Nonzero.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Three

/-! A nonzero microscopic stress response. If both cubic projections were
small in template units, the positive rigid translation detected by the
two magnetic windows would vanish. The argument uses only magnetic
limits, the cell Ward property and the three-box comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

open Response

variable {Q : Microscopic}

/-- Undo the cell factor before summing the two projected readings. -/
theorem Response.Cell.Buffer.tendsto_zero {u : Test} (d : Cell.Buffer u)
    (hν : IsFreeBoundaryState betaChi ν) (hbox : ThreeBox ν z)
    {Y : Part → ℕ → Observable} (hs : ∀ p, Response.Small p (responseTemplate (Y p))) :
    Tendsto (fun n => latticeReading ν z Y n (d.family n)) atTop (𝓝 0) := by
  have hp (p : Part) : Tendsto (fun n => measured ν z n (d.family n) p (Y p n))
      atTop (𝓝 0) := by
    refine (d.tendsto_measured (hs p) hν hbox).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [scaled, responseTemplate_scale (Y p) hn]
  simpa only [latticeReading, zero_add] using (hp .diagonal).add (hp .shear)

/-- This positive detector is independent of the existence of a continuum
stress tensor and of a calibration. -/
theorem CellResponse.positive_detector (hq : CellResponse ν z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (u : Test) (d : Cell.Buffer u), u.speed = 1 ∧ 0 < magneticReading μ u ∧
      Tendsto (fun n => latticeReading ν z (projection Q) n (d.family n)) atTop
        (𝓝 (magneticReading μ u)) := by
  obtain ⟨u, hu, hp⟩ := magnetic_detector h.normalized (one_half_pos.trans h.lower)
  obtain ⟨d⟩ := Cell.exists_buffer u
  exact ⟨u, d, hu, hp, d.tendsto_latticeReading_magnetic hq.ward hν hS h.convergence
    (spinKernelLimit_of_conformal hν hS h 2) hq.symmetry (fun p => (hq.estimate p).integrable)⟩

/-- The two projected response templates cannot both have vanishing
cubic-scale prediction at every positive fraction of the mesh length. -/
theorem CellResponse.not_small (hq : CellResponse ν z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ¬ ∀ p, Response.Small p (responseTemplate (projection Q p)) := by
  intro hs
  obtain ⟨u, d, _, hp, hlim⟩ := hq.positive_detector hν hS h
  have hb := threeBox hν (wall_of_twist hν ht) (spin_of_twist hν hS h ht)
  exact hp.ne' (tendsto_nhds_unique hlim (d.tendsto_zero hν hb hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
