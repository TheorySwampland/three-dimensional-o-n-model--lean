module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FiveLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ContinuousLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ScalarLimit

/-! The transverse free field at every ordered temperature for N ≥ 2.
The low-dimensional argument uses continuity/small.md, lines 23–98.
Both proofs start from the stated ergodic Gibbs law. The last equivalence
separates the scalar problem without changing its quantifiers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

theorem longitudinalZero_of_two_le {N : ℕ+} {β m : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}
    (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) :
    LongitudinalZero ν e := by
  by_cases h5 : 5 ≤ N.val
  · exact longitudinalZero_of_five_le h5 hβ he hm hmag
  have hlen : m = spontaneousMagnetization N β := by
    simpa only [hmag, norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg hm.le, mul_one]
      using ergodic_length_of_two_le hN hβ he
  let i : Fin N := ⟨0,N.property⟩
  let v := Longitudinal.axisSpin i
  let U := (ℝ ∙ (e.val - v.val))ᗮ.reflection
  have hu : U e.val = v.val := Submodule.reflection_sub
    ((norm_eq_of_mem_sphere e).trans (norm_eq_of_mem_sphere v).symm)
  have hμ : Face.IsMaximal β i (rotateLaw U ν) := by
    refine .of_mean (stationary_rotate U he.2.1) (gibbs_rotate U he.1) ?_
    rw [magnetization_rotate, hmag, U.map_smul, hu, hlen]
    rfl
  have ht : LongitudinalZero (rotateLaw U ν) v :=
    Radial.axis_zero hN (by omega) hβ (hm.trans_eq hlen) hμ
  unfold LongitudinalZero at ht ⊢
  refine ht.congr fun r => ?_
  simpa only [hu] using integral_direction_rotate_at_scale ν U r e.val
    (negativeLaplace Critical.plateau)

theorem goldstone_limit_of_two_le (N : ℕ+) (hN : 2 ≤ N.val) (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsErgodicGibbsState β ν)
    (m : ℝ) (hm : 0 < m) (e : Spin N) (hmag : magnetization ν = m • e.val) :
    ∃ (α : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ :=
  (goldstone_iff_longitudinal_of_two_le hN hβ hν hm hmag).mpr
    (longitudinalZero_of_two_le hN hβ hν hm hmag)

theorem goldstone_limit_iff_scalar_second :
    (∀ (N : ℕ+) (β : ℝ), 0 < β →
      ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
      ∀ m : ℝ, 0 < m → ∀ e : Spin N, magnetization ν = m • e.val →
      ∃ (α : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
        0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
        (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
        HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ) ↔
    (∀ β : ℝ, 0 < β →
      ∀ ν : ProbabilityMeasure (SpinConfiguration 1), IsErgodicGibbsState β ν →
      ∀ m : ℝ, 0 < m → ∀ e : Spin 1, magnetization ν = m • e.val →
      ∀ f : SpinTest 1, Tendsto (fun R : Scale =>
        ∫ σ, (fluctuation (magnetization ν) R σ f)^2 ∂ν.toMeasure) atTop (𝓝 0)) := by
  constructor
  · intro h β hβ ν hν m hm e hmag
    exact (goldstone_one_iff_second hβ hν hm hmag).mp (h 1 β hβ ν hν m hm e hmag)
  · intro h N β hβ ν hν m hm e hmag
    rcases (show 1 ≤ N.val from N.property).eq_or_lt with h1 | h2
    · have he : N = 1 := PNat.eq h1.symm
      subst N
      exact (goldstone_one_iff_second hβ hν hm hmag).mpr (h β hβ ν hν m hm e hmag)
    exact goldstone_limit_of_two_le N h2 β hβ ν hν m hm e hmag

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
