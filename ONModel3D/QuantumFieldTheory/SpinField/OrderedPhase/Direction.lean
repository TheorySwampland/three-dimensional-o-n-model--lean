module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SampleSource
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Projection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Ward

/-! A single spin direction paired with a compactly supported spatial
test. The finite support representation agrees with the full field
on every configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)
open Infrared

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {v : SpinSpace N}

def directionTest (b : SpinSpace N) : RealTest →L[ℝ] SpinTest N :=
  SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight b)

theorem directionTest_apply (b : SpinSpace N) (f : RealTest) (x : Point 2) :
    directionTest b f x = f x • b := rfl

def directionSource (R : Scale) (b : SpinSpace N) (g : RealTest)
    (hg : HasCompactSupport (⇑g)) : Source N :=
  scaledSource R (directionTest b g) (compactSample R g hg).support

theorem directionSource_apply (R : Scale) (b : SpinSpace N) (g : RealTest)
    (hg : HasCompactSupport (⇑g)) (x : Site) :
    directionSource R b g hg x = R.val ^ (-(5 : ℝ)/2) • (g (samplePoint R x) • b) := by
  rw [directionSource,scaledSource,Finsupp.smul_apply]
  by_cases hx : x ∈ (compactSample R g hg).support
  · rw [sampleSource_apply R _ hx,directionTest_apply]
  · rw [sampleSource,Finsupp.indicator_of_notMem hx,← compactSample_apply R g hg x,
      Finsupp.notMem_support_iff.mp hx,zero_smul]

theorem centered_directionSource (ht : IsTranslationInvariant ν) (hv : magnetization ν = v)
    (R : Scale) (b : SpinSpace N) (g : RealTest) (hg : HasCompactSupport (⇑g))
    (σ : SpinConfiguration N) :
    centered ν (directionSource R b g hg) σ = fluctuation v R σ (directionTest b g) := by
  rw [directionSource,centered_scaledSource ht hv]
  have h : HasSum (fun x => atom v R σ x (directionTest b g))
      (fluctuation v R σ (directionTest b g)) :=
    (hasSum_atom v R σ).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (directionTest b g))
  rw [← h.tsum_eq]
  apply Eq.symm
  apply tsum_eq_sum
  intro x hx
  rw [atom_apply,directionTest_apply,← compactSample_apply R g hg x,
    Finsupp.notMem_support_iff.mp hx,zero_smul,inner_zero_left,mul_zero]

theorem rotate_pairing_support (a : Site →₀ ℝ) (u : Source N) (w : SpinSpace N) :
    (∑ x ∈ u.support, a x * ⟪u x,w⟫_ℝ) = ∑ x ∈ a.support, a x * ⟪u x,w⟫_ℝ := by
  trans ∑ x ∈ u.support ∪ a.support, a x * ⟪u x,w⟫_ℝ
  · apply Finset.sum_subset Finset.subset_union_left
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx,inner_zero_left,mul_zero]
  · symm
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx,zero_mul]

theorem directionSource_pairing (R : Scale) (b w : SpinSpace N) (g : RealTest)
    (hg : HasCompactSupport (⇑g)) (a : Site →₀ ℝ) :
    (∑ x ∈ (directionSource R b g hg).support, a x * ⟪directionSource R b g hg x,w⟫_ℝ) =
      R.val ^ (-(5 : ℝ)/2) * ((∑ x ∈ a.support, a x * g (samplePoint R x)) * ⟪b,w⟫_ℝ) := by
  rw [rotate_pairing_support,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [directionSource_apply,real_inner_smul_left,real_inner_smul_left]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
