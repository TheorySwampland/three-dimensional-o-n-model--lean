module

public import ONModel3D.StatisticalMechanics.FixedCenter.Contrast
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Conditional

/-! Conditional comparison for a product of two angular words. At fixed
radii the second sector is integrated first. The coefficient of the first
word is nonnegative, as in center-plane/twoblock.md, lines 17–26. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Radial
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
open scoped ComplexConjugate unitInterval

variable {V E : Type} {P Q : Sector} {t : ℝ}

variable [Fintype V] [Fintype E]

private theorem angular_affine (P : Sector) (x y : E → V) {J : E → ℝ} {h : V → ℝ}
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (u : V → I) (r t : ℝ) (p : Letters V) :
    average P.μ P.dir x y J h (fun a => r + t * angular P.dir p a) u =
      r + t * average P.μ P.dir x y J h (angular P.dir p) u := by
  simpa only [mul_one, Graph.average_const P x y hJ hh] using
    Graph.average_linear P x y (J := J) (h := h) u r t (F := fun _ => 1)
      continuous_const (continuous_angular P.cont p)

variable (S : Graph V E) (P Q : Sector) (t : ℝ) (p q : Letters V) (u : V → I)

private theorem partial_score (a : V → P.Ω) :
    let g := response Q S.x S.y S.K S.g q (otherBlock u)
    average Q.μ Q.dir S.x S.y S.K S.g (fun b => score t p q (sample P Q u a b)) (otherBlock u) =
      -g + ((1+t*g)*lengthProduct p u)*angular P.dir p a := by
  intro g
  let v := lengthProduct p u * angular P.dir p a
  have hh (b : V → Q.Ω) :
      score t p q (sample P Q u a b) =
        v + ((t*v-1) * lengthProduct q (otherBlock u))*angular Q.dir q b := by
    rw [score_sample]
    unfold contrast v
    ring
  simp only [hh]
  rw [angular_affine Q S.x S.y S.hK S.hg]
  unfold v g response
  ring

theorem conditional_score :
    S.conditional P Q (score t p q) u =
      contrast t (response P S.x S.y S.J S.h p u)
        (response Q S.x S.y S.K S.g q (otherBlock u)) := by
  simp only [Graph.conditional, partial_score S P Q t p q u]
  rw [angular_affine P S.x S.y S.hJ S.hh]
  unfold response contrast
  ring

theorem conditional_comparison (hP : Ordered P) (hQ : Ordered Q) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (x : V) :
    S.conditional P Q (score t p q) u * S.conditional P Q (spin x) u ≤
      S.conditional P Q (score t p q * spin x) u := by
  let g := response Q S.x S.y S.K S.g q (otherBlock u)
  let k := (1+t*g) * lengthProduct p u
  have hk : 0 ≤ k := mul_nonneg
    (contrast_coeff ht (hQ.response_mem S.x S.y S.hK S.hg q (otherBlock u))) (product_mem p u).1
  have hh (a : V → P.Ω) :
      average Q.μ Q.dir S.x S.y S.K S.g
        (fun b => (score t p q * spin x) (sample P Q u a b)) (otherBlock u) =
        (-g * radius u x) * face P.dir x a +
          (k * radius u x) * (angular P.dir p * face P.dir x) a := by
    simp only [Pi.mul_apply, spin_sample, mul_comm _ (radius u x * face P.dir x a)]
    rw [Graph.average_scale, partial_score]
    unfold k g
    ring
  have hf : Continuous (face P.dir x) := (Word.face x).continuous P.cont
  rw [conditional_score, S.conditional_spin, Graph.conditional]
  simp only [hh]
  rw [Graph.average_linear P S.x S.y u _ _ hf ((continuous_angular P.cont p).mul hf)]
  have hp := hP.assoc S.x S.y S.hJ S.hh p x u
  refine le_trans (le_of_eq ?_) (add_le_add_right
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hk (radius_nonneg u x))) _)
  unfold k g contrast response
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
