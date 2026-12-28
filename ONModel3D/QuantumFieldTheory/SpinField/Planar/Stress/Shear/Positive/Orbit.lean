module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Turn

/-! Four in-plane orientations suffice. The response may be chosen
separately for each two-window experiment, and no covariance of the
probe itself under the rotations is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open Fixed.Construction.Response (Test Triple velocity magneticReading magnetic_detector)

/-- Read the four orientations in common integration coordinates. -/
def quarter (Δ : ℝ) (P : PairResponse) (u : Test) (p : Triple) (k : Fin 4) : ℝ :=
  physical Δ P ((turn k).mulVec p.1) ((turn k).mulVec (p.2 0)) ((turn k).mulVec (p.2 1))
    (rotate k (strain (velocity u.stream) p.1))

def orbitReading (Δ : ℝ) (P : PairResponse) (u : Test) : ℝ :=
  ∫ p : Triple, ((∑ k, quarter Δ P u p k) / 4) * (u.left (p.2 0) * u.right (p.2 1))

variable {P : PairResponse}

theorem Prepared.orbit_zero (hP : Prepared K Δ P)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0)) (u : Test) :
    orbitReading Δ P u = 0 := by
  have hz (p : Triple) : (∑ k, quarter Δ P u p k) = 0 := by
    simp only [quarter, turned_physical]
    by_cases hd : p.1 ≠ p.2 0 ∧ p.1 ≠ p.2 1 ∧ p.2 0 ≠ p.2 1
    · have hp : Proper (inversion (p.2 0 - p.1)) (inversion (p.2 1 - p.1)) :=
        ⟨Insertion.Radial.inv_ne (sub_ne_zero.mpr hd.1.symm),
         Insertion.Radial.inv_ne (sub_ne_zero.mpr hd.2.1.symm),
         Insertion.Radial.inv_injective.ne (fun e => hd.2.2 (sub_left_inj.mp e))⟩
      simp only [ite_eq_left hd, ← Finset.mul_sum, hP.cancel hν hS h hb hp, mul_zero]
    · simp [hd]
  simp only [orbitReading, hz, zero_div, zero_mul, integral_zero]

/-- A single rigid Ward experiment averaged over four directions.
Each response coefficient may be recovered in pointwise closure from
bounded probes of the magnetic radial Hilbert space. -/
def OrbitTest (μ : FieldLaw 2) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ u : Test, u.speed = 1 →
    magneticReading μ u ∈ closure ((fun P => orbitReading Δ P u) '' {P | Prepared K Δ P})

theorem not_zero_of_orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : OrbitTest μ K Δ) :
    ¬ Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0) := by
  intro hb
  obtain ⟨u, hs, hp⟩ := magnetic_detector h.normalized (one_half_pos.trans h.lower)
  have hz : magneticReading μ u ∈ ({0} : Set ℝ) := by
    refine closure_minimal ?_ isClosed_singleton (hw u hs)
    rintro _ ⟨P, hP, rfl⟩
    exact Prepared.orbit_zero hP hν hS h hb u
  exact hp.ne' hz

theorem positive_of_orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : OrbitTest μ K Δ) :
    0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
  have hl := square_tendsto hν hS h
  have hp : 0 ≤ sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    exact square_nonneg (magneticExtension_conformal hν hS h)
      (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) hr.1 hr.2
  exact hp.lt_of_ne fun he => not_zero_of_orbit hν hS h hw (by rwa [← he] at hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
