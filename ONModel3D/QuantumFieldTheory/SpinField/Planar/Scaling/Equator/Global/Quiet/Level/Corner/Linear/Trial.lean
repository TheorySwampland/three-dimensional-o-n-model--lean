module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Family.Mixture
public import UniqueCFT.Entropy.WordFinite
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import Mathlib.Tactic.Linarith

/-! The relative entropy of two vector states on a matrix factor.
The two diagonalizations give a stationary point of the variational
integral even when either density matrix has a kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear

open Filter MeasureTheory Set
open Level.Relative
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z Ω : H} {p q s t : ℝ}

/-- The relative entropy of x against Ω on M. -/
def cost (M : VonNeumannAlgebra H) (x Ω : H) : ℝ := relative M (expect x) (expect Ω)

def FiniteAt (M : VonNeumannAlgebra H) (x Ω : H) : Prop :=
  IntegrableOn (integrand (score M (expect x) (expect Ω))) (Ioi 0)

def Supported (M : VonNeumannAlgebra H) (x Ω : H) : Prop :=
  ∀ a ∈ M, a Ω = 0 → a x = 0

private theorem stationary_score (ht : 0 < t) {a : H →L[ℂ] H} (ha : a ∈ M)
    (he : ∀ b ∈ M, expect x b = (t : ℂ) * expect x (star a * b) +
      expect Ω (b * star a)) :
    score M (expect x) (expect Ω) t = (expect x a).re := by
  have hh (b : H →L[ℂ] H) (hb : b ∈ M) : (⟪x,b x⟫_ℂ).re =
      t * (⟪a x,b x⟫_ℂ).re + (⟪star b Ω,star a Ω⟫_ℂ).re := by
    have h := congrArg Complex.re (he b hb)
    rw [expect_apply,expect_star_mul,Complex.add_re,Complex.re_ofReal_mul] at h
    rw [← expect_star_mul Ω (star b) (star a),star_star]
    exact h
  have hu := hh a ha
  have hu' : (⟪x,a x⟫_ℂ).re = t * ‖a x‖ ^ 2 + ‖star a Ω‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (a x),← inner_self_eq_norm_sq (𝕜 := ℂ) (star a Ω)]
    exact hu
  refine le_antisymm (ciSup_le ?_) ((le_of_eq ?_).trans (le_ciSup (bounded M x Ω ht) ⟨a,ha⟩))
  · intro b
    rw [score_term,expect_apply]
    have h₁ := mul_nonneg ht.le (sq_nonneg ‖a x - b.val x‖)
    have h₂ := sq_nonneg ‖star b.val Ω - star a Ω‖
    rw [norm_sub_sq (𝕜 := ℂ)] at h₁ h₂
    change 0 ≤ t * (‖a x‖ ^ 2 - 2 * (⟪a x,b.val x⟫_ℂ).re + ‖b.val x‖ ^ 2) at h₁
    change 0 ≤ ‖star b.val Ω‖ ^ 2 - 2 * (⟪star b.val Ω,star a Ω⟫_ℂ).re + ‖star a Ω‖ ^ 2 at h₂
    linarith only [hu',hh b.val b.property,h₁,h₂]
  · rw [score_term,expect_apply]
    change _ = 2 * (⟪x,a x⟫_ℂ).re - (t * ‖a x‖ ^ 2 + ‖star a Ω‖ ^ 2)
    linarith only [hu']

variable {n m : ℕ} {R : Spectrum M (Fin n)} {S : Spectrum M (Fin m)}

private theorem spectral_score (hR : R.Diagonal x) (hS : S.Diagonal Ω) (ht : 0 < t) :
    score M (expect x) (expect Ω) t = ∑ i, ∑ j,
      R.overlap S x i j * R.weights x i / (S.weights Ω j + t * R.weights x i) := by
  refine Eq.trans ?_ (R.optimum_value S (S.weights Ω) hR t)
  have ha := R.optimum_mem S (S.weights Ω) x t
  apply stationary_score ht (star_mem ha)
  intro b hb
  rw [star_star,hS _ (mul_mem hb ha)]
  exact R.equation S (S.weights Ω) hR (fun j => (S.ray j).weight_nonneg Ω) ht b hb

theorem relative_spectral (hx : ‖x‖ = 1) (hs : Supported M x Ω) (hS : S.Diagonal Ω)
    (h : Factor M) :
    cost M x Ω + factorEntropy x M = -∑ j, S.weights x j * Real.log (S.weights Ω j) := by
  obtain ⟨_,R,hR⟩ := h.exists_diagonal x
  have hw (j : Fin m) (hj : 0 < S.weights x j) : 0 < S.weights Ω j := by
    refine lt_of_le_of_ne ((S.ray j).weight_nonneg Ω) fun hz => hj.ne' ?_
    exact ((S.ray j).weight_zero_iff x).mpr
      (hs _ (S.ray j).mem (((S.ray j).weight_zero_iff Ω).mp hz.symm))
  have hi := hR.integral S hx hw (fun _ ht => spectral_score hR hS ht)
  unfold cost relative
  rw [hi,hR.factor_eq]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear
