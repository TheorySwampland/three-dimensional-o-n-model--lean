module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Motion
public import NonzeroQFT.EuclideanTranslationTest
import NonzeroQFT.EuclideanCutoff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Translation invariance on full joint test spaces for any meshing.
In dimension three, central inversion then reduces the remaining
orthogonal invariance to proper rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint translateTest translateTest_apply
  continuous_translateTest translationSite tendsto_latticePoint_translationSite)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n : ℕ}

theorem tsum_jointTerm_translate (ht : IsTranslationInvariant ν) (b : Spacing)
    (l : Fin n → Fin N) (f : Test 2 n) (d : Site) :
    (∑' z, jointTerm ν b l (translateTest (latticePoint b.val d) f) z) =
      ∑' z, jointTerm ν b l f z := by
  apply tsum_jointTerm_reindex b l (Equiv.addLeft d) (ht d)
  intro z
  rw [translateTest_apply]
  apply congrArg f
  funext j i
  change b.val * (z j i : ℝ) + b.val * (d i : ℝ) = b.val * ((d i + z j i : ℤ) : ℝ)
  rw [Int.cast_add, mul_add, add_comm]

theorem JointConvergence.translation (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (ha : Vanishing a) (l : Fin n → Fin N) (v : Point 2) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun j => x j + v)) : M n l g = M n l f := by
  have := h.neBot
  let u (j : ℕ) := latticePoint (a j).val (translationSite (a j).val v)
  have hu : Tendsto u atTop (𝓝 v) := tendsto_latticePoint_translationSite
    (a := fun j => (a j).val) ⟨fun j => (a j).property,ha⟩ v
  have hg : translateTest v f = g := SchwartzMap.ext fun x =>
    (translateTest_apply v f x).trans (hfg x).symm
  have hv : Tendsto (fun j => translateTest (u j) f) atTop (𝓝 g) := by
    rw [← hg]
    exact ((continuous_translateTest f).tendsto v).comp hu
  exact tendsto_nhds_unique_of_eventuallyEq (h.moving ht hp he l hv) (h.tsum l f)
    (Eventually.of_forall fun p =>
      tsum_jointTerm_translate ht (a p.1) l f (translationSite (a p.1).val v))

theorem JointConvergence.euclidean_of_rotation (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (hc : HasCubicSymmetry ν) (ha : Vanishing a)
    (hr : ∀ (k : ℕ) (l : Fin k → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ),
      Q.transpose * Q = 1 → Q.det = 1 → ∀ f g : Test 2 k,
      (∀ x, g x = f (fun j => Q.mulVec (x j))) → M k l g = M k l f)
    (n : ℕ) (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2)
    (hQ : Q.transpose * Q = 1) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun j => Q.mulVec (x j) + v)) : M n l g = M n l f := by
  let t := translateTest v f
  have hlin (x) : g x = t (fun j => Q.mulVec (x j)) := by
    simpa only [t, translateTest_apply] using hfg x
  apply Eq.trans _ (h.translation ht hp he ha l v f t (translateTest_apply v f))
  have hd : Q.det * Q.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hQ
  rcases mul_self_eq_one_iff.mp hd with hdet | hdet
  · exact hr n l Q hQ hdet t g hlin
  let u := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) t
  have hu (x) : u x = t (-x) := rfl
  apply Eq.trans _ (h.inversion hc l t u hu)
  apply hr n l (-Q) (by simpa using hQ) (by norm_num [Matrix.det_neg, hdet]) u g
  intro x
  simpa only [hu, Matrix.neg_mulVec, Pi.neg_def, neg_neg] using hlin x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
