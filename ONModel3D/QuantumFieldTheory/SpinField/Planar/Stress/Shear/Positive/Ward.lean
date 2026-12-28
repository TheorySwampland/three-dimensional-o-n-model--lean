module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Bound

/-! Translating just the first of two disjoint magnetic windows gives
a nonzero response. A radial realization of this one experiment
already forces a strictly positive shear coefficient, before any
mixed stress kernel has been constructed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Fixed.Construction.Response (Test Triple magneticReading magnetic_detector velocity velocity_trace)

variable {K : Kernel 2} {Δ B : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- Invert the two exterior magnetic points about the tested point.
The factor one half converts the neutral color sum to a single real
component. Values at collisions are discarded. -/
def physical (Δ : ℝ) (P : PairResponse) (x y z : Point 2) (A : Tensor) : ℝ :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then
    Inversion.power Δ y x * Inversion.power Δ z x / 2 *
      P (inversion (y - x)) (inversion (z - x)) A
  else 0

def reading (Δ : ℝ) (P : PairResponse) (u : Test) : ℝ :=
  ∫ p : Triple, physical Δ P p.1 (p.2 0) (p.2 1) (strain (velocity u.stream) p.1) *
    (u.left (p.2 0) * u.right (p.2 1))

theorem Admitted.physical_zero {P : PairResponse} (hP : Admitted K Δ P)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (x y z : Point 2) (A : Tensor) (ht : A.trace = 0) :
    physical Δ P x y z A = 0 := by
  unfold physical
  split
  · rename_i hh
    have hp := Insertion.Radial.inv_ne (sub_ne_zero.mpr hh.1.symm)
    have hq := Insertion.Radial.inv_ne (sub_ne_zero.mpr hh.2.1.symm)
    have hne : inversion (y - x) ≠ inversion (z - x) :=
      Insertion.Radial.inv_injective.ne (fun e => hh.2.2 (sub_left_inj.mp e))
    rw [hP.vanishes hc hb hp hq hne A ht, mul_zero]
  · rfl

theorem Admitted.reading_zero {P : PairResponse} (hP : Admitted K Δ P)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0)) (u : Test) :
    reading Δ P u = 0 := by
  simp only [reading, hP.physical_zero hc hb _ _ _ _ (velocity_trace _ _), zero_mul, integral_zero]

/-- It suffices to recover the scalar translation reading as a limit
of permitted two-leg readings. The probe may depend on the windows.
No Ward identity with general magnetic words is assumed. -/
def TranslationTest (μ : FieldLaw 2) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ u : Test, u.speed = 1 →
    magneticReading μ u ∈ closure ((fun P => reading Δ P u) '' {P | Admitted K Δ P})

theorem not_zero (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hu : UnitCovariance μ Δ) (hΔ : 0 < Δ) (hw : TranslationTest μ K Δ) :
    ¬ Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0) := by
  intro hb
  obtain ⟨u, hs, hp⟩ := magnetic_detector hu hΔ
  have hz : magneticReading μ u ∈ ({0} : Set ℝ) := by
    refine closure_minimal ?_ isClosed_singleton (hw u hs)
    rintro _ ⟨P, hP, rfl⟩
    exact Admitted.reading_zero hP hc hb u
  exact hp.ne' hz

theorem positive_limit (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hu : UnitCovariance μ Δ) (hΔ : 0 < Δ) (hw : TranslationTest μ K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) : 0 < B := by
  have hp : 0 ≤ B := by
    refine ge_of_tendsto hb ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    exact square_nonneg hc (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) hr.1 hr.2
  exact hp.lt_of_ne fun he => not_zero hc hu hΔ hw (he ▸ hb)

theorem positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : TranslationTest μ K Δ) :
    0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) :=
  positive_limit (magneticExtension_conformal hν hS h) h.normalized
    (one_half_pos.trans h.lower) hw (square_tendsto hν hS h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
