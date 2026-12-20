module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Translation
public import NonzeroQFT.OSClusterProduct
public import NonzeroQFT.OSReality

/-! Ordinary products of two labelled spin polynomials. The squared
norm of either polynomial is itself a joint moment with a doubled word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor clusterTensor_apply
  conjugateTest conjugateTest_apply translateTest translateTest_apply)
open scoped Topology

variable {N : ℕ+} {n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

theorem word_clusterTensor (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (q : Fin m → Fin N) (f : Test 2 n) (g : Test 2 m)
    (v : Point 2) (σ : SpinConfiguration N) :
    word ν b r (Fin.append l q) (clusterTensor f g v) σ =
      word ν b r l f σ * word ν b r q (translateTest (-v) g) σ := by
  let e : ((Fin n → ↥(box r)) × (Fin m → ↥(box r))) ≃ (Fin (n+m) → ↥(box r)) :=
    Fin.appendEquiv n m
  unfold word
  rw [Finset.sum_mul_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  have hl (i : Fin n) : (e (z,y) (Fin.castAdd m i)).val = (z i).val := by simp [e]
  have hr (i : Fin m) : (e (z,y) (Fin.natAdd n i)).val = (y i).val := by simp [e]
  unfold wordTerm jointPoint
  rw [clusterTensor_apply,translateTest_apply]
  simp only [Fin.prod_univ_add, hl, hr, Fin.append_left, Fin.append_right,
    pow_add, Complex.ofReal_mul, ← sub_eq_add_neg]
  ring!

theorem word_conjugate (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (f : Test 2 n) (σ : SpinConfiguration N) :
    word ν b r l (conjugateTest n f) σ = starRingEnd ℂ (word ν b r l f σ) := by
  simp only [word,wordTerm,conjugateTest_apply,map_sum,map_mul,Complex.conj_ofReal]

def doubleTest (f : Test 2 n) : Test 2 (n+n) :=
  clusterTensor f (conjugateTest n f) 0

theorem doubleTest_apply (f : Test 2 n) (x : Config 2 (n+n)) :
    doubleTest f x =
      f (fun i => x (Fin.castAdd n i)) * starRingEnd ℂ (f (fun j => x (Fin.natAdd n j))) := by
  simp only [doubleTest,clusterTensor_apply,conjugateTest_apply,sub_zero]

def wordSquare (M : MomentFamily N) (l : Fin n → Fin N) (f : Test 2 n) : ℝ :=
  (M (n+n) (Fin.append l l) (doubleTest f)).re

theorem integral_word_square (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (f : Test 2 n) :
    (∫ σ, ‖word ν b r l f σ‖^2 ∂ν.toMeasure) =
      (jointSum ν b (box r) (Fin.append l l) (doubleTest f)).re := by
  have hzero : translateTest (-0) (conjugateTest n f) = conjugateTest n f := by
    ext x
    simp
  rw [← integral_word]
  simp only [doubleTest,word_clusterTensor,hzero,word_conjugate,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.ofReal_re]

theorem JointConvergence.wordSquare (h : JointConvergence ν a M L)
    (l : Fin n → Fin N) (f : Test 2 n) :
    Tendsto (fun p => ∫ σ, ‖word ν (a p.1) p.2 l f σ‖^2 ∂ν.toMeasure)
      L (𝓝 (Critical.wordSquare M l f)) := by
  simp only [integral_word_square]
  exact Complex.continuous_re.continuousAt.tendsto.comp (h.tendsto _ _ _)

theorem JointConvergence.wordSquare_nonneg (h : JointConvergence ν a M L)
    (l : Fin n → Fin N) (f : Test 2 n) : 0 ≤ Critical.wordSquare M l f := by
  have := h.neBot
  exact ge_of_tendsto (h.wordSquare l f) (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => sq_nonneg _)

theorem JointConvergence.wordSquare_translate (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (ha : Vanishing a) (l : Fin n → Fin N) (v : Point 2) (f : Test 2 n) :
    Critical.wordSquare M l (translateTest v f) = Critical.wordSquare M l f := by
  unfold Critical.wordSquare
  apply congrArg Complex.re
  apply h.translation ht hp he ha _ v
  intro x
  simp only [doubleTest_apply,translateTest_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
