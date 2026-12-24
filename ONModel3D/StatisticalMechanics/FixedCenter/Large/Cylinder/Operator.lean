module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! Continuous kernels on a compact probability space. The powers of a
Hermitian kernel are bounded by its Hilbert–Schmidt norms,
center-plane/tilt-cost.md, lines 49–60 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter
open scoped ComplexConjugate

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X] (ρ : Measure X) [IsProbabilityMeasure ρ]


omit [IsProbabilityMeasure ρ] [SecondCountableTopology X] [T2Space X] in
theorem integrable_of_continuous [IsFiniteMeasure ρ] {f : X → 𝕜} (hf : Continuous f) :
    Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The action of a kernel on a function. -/
def act (K : C(X × X, 𝕜)) (g : C(X, 𝕜)) : C(X, 𝕜) :=
  ⟨fun x => ∫ y, K (x, y) * g y ∂ρ, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ρ) (f := fun x y => K (x, y) * g y)
        (K.continuous.mul (g.continuous.comp continuous_snd)) isCompact_univ⟩

/-- The composition of two kernels. -/
def comp (K L : C(X × X, 𝕜)) : C(X × X, 𝕜) :=
  ⟨fun p => ∫ y, K (p.1, y) * L (y, p.2) ∂ρ, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ρ)
        (f := fun (p : X × X) y => K (p.1, y) * L (y, p.2))
        ((K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
          (L.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
        isCompact_univ⟩

theorem act_apply (K : C(X × X, 𝕜)) (g : C(X, 𝕜)) (x : X) :
    act ρ K g x = ∫ y, K (x, y) * g y ∂ρ := rfl

theorem comp_apply (K L : C(X × X, 𝕜)) (x z : X) :
    comp ρ K L (x, z) = ∫ y, K (x, y) * L (y, z) ∂ρ := rfl

omit [T2Space X] in
private theorem swap {f : X → X → 𝕜} (hf : Continuous (Function.uncurry f)) :
    ∫ x, ∫ y, f x y ∂ρ ∂ρ = ∫ y, ∫ x, f x y ∂ρ ∂ρ :=
  integral_integral_swap (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem act_comp (K L : C(X × X, 𝕜)) (g : C(X, 𝕜)) :
    act ρ (comp ρ K L) g = act ρ K (act ρ L g) := by
  ext x
  simp only [act_apply, comp_apply, ← integral_mul_const, ← integral_const_mul]
  rw [swap ρ (f := fun z y => K (x, y) * L (y, z) * g z)
    (((K.continuous.comp (continuous_const.prodMk continuous_snd)).mul
      (L.continuous.comp (continuous_snd.prodMk continuous_fst))).mul
        (g.continuous.comp continuous_fst))]
  simp only [mul_assoc]

theorem comp_assoc (K L M : C(X × X, 𝕜)) :
    comp ρ (comp ρ K L) M = comp ρ K (comp ρ L M) := by
  ext ⟨x, w⟩
  simp only [comp_apply, ← integral_mul_const, ← integral_const_mul]
  rw [swap ρ (f := fun z y => K (x, y) * L (y, z) * M (z, w))
    (((K.continuous.comp (continuous_const.prodMk continuous_snd)).mul
      (L.continuous.comp (continuous_snd.prodMk continuous_fst))).mul
        (M.continuous.comp (continuous_fst.prodMk continuous_const)))]
  simp only [mul_assoc]

/-- The product of `n+1` copies of a kernel. -/
def power (K : C(X × X, 𝕜)) : ℕ → C(X × X, 𝕜)
  | 0 => K
  | n + 1 => comp ρ K (power K n)

theorem power_succ (K : C(X × X, 𝕜)) (n : ℕ) :
    power ρ K (n + 1) = comp ρ K (power ρ K n) := rfl

theorem comp_power (K : C(X × X, 𝕜)) (m n : ℕ) :
    comp ρ (power ρ K m) (power ρ K n) = power ρ K (m + n + 1) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih =>
    rw [power_succ, comp_assoc, ih, show m + 1 + n + 1 = (m + n + 1) + 1 by omega]
    rfl

theorem iterate_act (K : C(X × X, 𝕜)) (g : C(X, 𝕜)) (n : ℕ) :
    (act ρ K)^[n + 1] g = act ρ (power ρ K n) g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, power_succ, act_comp]

def Hermitian (K : C(X × X, 𝕜)) : Prop := ∀ x y, K (y, x) = conj (K (x, y))

variable {ρ}

theorem Hermitian.comp_power {K : C(X × X, 𝕜)} (hK : Hermitian K) (n : ℕ) :
    Hermitian (power ρ K n) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    intro x y
    have he : power ρ K (n + 1) = comp ρ (power ρ K n) K :=
      (Cylinder.comp_power ρ K n 0).symm.trans rfl
    rw [he, comp_apply, ← he, power_succ, comp_apply, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [map_mul]
    rw [ih z y, hK x z, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
