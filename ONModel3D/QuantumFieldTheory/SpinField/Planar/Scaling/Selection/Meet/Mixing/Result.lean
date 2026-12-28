module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Recovery

/-! Temporal decay of the real conditional prediction on a
stationary letter table recovered from a magnetic cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing

open Reference Reading.Orbit Critical NonGaussian Stress MeasureTheory Filter
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {q p : Letters A} {C : ℝ}

theorem Bound.iterate (h : Bound p C) (hC : 0 ≤ C) (hc : Interior K) (hb : 0 < b)
    (he : ∀ V x, Tendsto (fun n => entries (K.push^[n] p) V x) atTop (𝓝 (entries q V x))) :
    Bound q C := by
  refine Bound.limit (u := fun n => K.push^[n] p) he (Eventually.of_forall fun n => ?_)
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.push hC hc hb

variable [Nonempty A] {U : Reader A} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest} {Δ : ℝ}

/-- No a priori estimate for the time dependence or the response
operator is needed. Recovery here only means entrywise convergence. -/
theorem Local.temporal (hU : Local U)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hμ : μ ∈ clusterLaws ν S f) (hΔ : ConformalLaw μ Δ)
    (hc : Interior K) (hb : 0 < b) (hk : K.push q = q)
    (he : ∀ V x, Tendsto (fun n => entries (K.push^[n] (U.sensor.draw μ)) V x)
      atTop (𝓝 (entries q V x))) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ Temporal hk r C := by
  have hm := (hU.bound hν hS hμ hΔ).iterate (by norm_num) hc hb he
  exact (hm.mixing hk (by norm_num)).temporal (Erase.private_of_cell hc) (by norm_num)

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] {G : Source} {p₀ : Table A}

theorem Local.realization (hU : Local U)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hμ : μ ∈ clusterLaws ν S f) (hΔ : ConformalLaw μ Δ)
    (hc : Interior K) (hb : 0 < b) (R : Realization K U G p₀ μ q) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ Temporal R.letter.fixed r C := by
  refine hU.temporal hν hS hμ hΔ hc hb R.letter.fixed fun V x => ?_
  exact tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (continuous_entries.continuousAt.tendsto.comp R.sample) V) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing
