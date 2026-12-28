module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Contact

/-! Physical inputs to the intrinsic potential argument. The table offset
is chosen on a subsequence. The loop is tested at the measured radii
before they are replaced by their limiting profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {V : ℕ → ℝ → ℝ → ℝ}

/-- The angular subsequence formula before the additive constant is identified. -/
def profile (p : RealTest) (δ : FieldLaw 2 → ℝ) (P : FieldLaw 2) (c s : ℝ) : ℝ :=
  c + Real.pi * ∫ u in (0 : ℝ)..s, δ (Orbit.timeAct p u P)

/-- Fixed secants, finite cap limits and a common column for both contacts.
The constant may initially depend on all choices in the extraction. -/
structure Source (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (δ : FieldLaw 2 → ℝ) (V : ℕ → ℝ → ℝ → ℝ) where
  arm : Secant ν S p δ
  budget : arm.Budget
  order : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y
  measurable : ∀ k, Measurable (Function.uncurry (V k))
  bound : ∃ C : ℝ, 0 ≤ C ∧ Diagonal V C
  shoulder : Shoulder
  experiment : Experiment (clusterLaws ν S p)
  column : ∀ t : ℕ → ℝ, ∀ P ∈ clusterLaws ν S p, Tendsto t atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P) →
    ∃ (σ : ℕ → ℕ) (c : ℝ), Tendsto σ atTop atTop ∧
      Reads V (t ∘ σ) (profile p δ P c) ∧
      Contact experiment shoulder V (t ∘ σ) P (speed (Orbit.timeAct p) δ P)

theorem Source.input (H : Source ν S p δ V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    Input (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (Orbit.timeAct p) δ V := by
  obtain ⟨C, hC, hd⟩ := H.bound
  refine ⟨H.shoulder.delay, H.experiment, C, hC, H.order,
    fun _ hP => H.arm.lower_orbit hν hS hp hP, ?_⟩
  intro t P hP ht hl
  obtain ⟨σ, c, hσ, hr, hc⟩ := H.column t P hP ht hl
  have hf : Trace (profile p δ P c) (speed (Orbit.timeAct p) δ P) C := by
    refine ⟨hr.bound (ht.comp hσ) hd, fun s => mul_nonneg Real.pi_pos.le
      (H.arm.nonneg (Orbit.timeAct_mem hν hS hp hP s)),
      H.arm.interval hν hS hp H.budget hP, fun s => ?_⟩
    simp only [profile, speed, intervalIntegral.integral_const_mul, intervalIntegral.integral_same,
      mul_zero, add_zero]
  exact ⟨σ, _, hσ, hf, hr, hc.reports hP H.measurable hf hr⟩

theorem Source.intrinsic (H : Source ν S p δ V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ m, Increment (clusterLaws ν S p) (Orbit.timeAct p) m δ ∧
      PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (Orbit.timeAct p) m V ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) :=
  probe hν hS hp (H.input hν hS hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
