module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Variance

/-! A signed change with zero mass in each cell cancels the common
output and the old letter center. The remaining remainder is controlled
by the sum of absolute masses of the signed changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Recovery.Letter
open UniqueCFT.Report (Law)

def differential {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (p : I → Law A) (v : I → A → ℝ) (f : (I → A) → ℝ) : ℝ :=
  ∑ i, ∑ a, v i a * (Law.array p).mean (fun y => f (Function.update y i a))

def direction {I A E : Type} [Fintype I] [Fintype A] [AddCommMonoid E] [SMul ℝ E]
    (v : I → A → ℝ) (X : I → A → E) : E :=
  ∑ i, ∑ a, v i a • X i a

theorem linearize {I A E : Type} [Fintype I] [Fintype A] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {L b : ℝ}
    (p : I → Law A) (v : I → A → ℝ) (X : I → A → E)
    (hv : ∀ i, ∑ a, v i a = 0) (h : Noise.Control f L) (hb : 0 ≤ b)
    (hx : ∀ i a, ‖X i a‖ ≤ b) :
    |differential p v (fun y => f (Noise.input X y)) -
      fderiv ℝ f (Noise.expected p X) (direction v X)| ≤
      2*L*b*(Noise.size p X + 2*b) * ∑ i, ∑ a, |v i a| := by
  let F (y : I → A) := f (Noise.input X y)
  let D := fderiv ℝ f (Noise.expected p X)
  let U (i : I) (a : A) :=
    (Law.array p).mean (fun y => F (Function.update y i a)) - (Law.array p).mean F -
      D (X i a - Noise.center (p i) (X i))
  let M := 2*L*b*(Noise.size p X + 2*b)
  have hc (i : I) (c : ℝ) : ∑ a, v i a*c = 0 := by
    rw [← Finset.sum_mul,hv i,zero_mul]
  have he (i : I) : (∑ a, v i a * U i a) =
      (∑ a, v i a * (Law.array p).mean (fun y => F (Function.update y i a))) -
        ∑ a, v i a * D (X i a) := by
    simp only [U,mul_sub,map_sub,Finset.sum_sub_distrib,hc,sub_zero]
  have hs :
      (∑ i, ∑ a, v i a * U i a) = differential p v F - D (direction v X) := by
    simp only [he,Finset.sum_sub_distrib,differential,direction,map_sum,map_smul,smul_eq_mul]
  change |differential p v F - D (direction v X)| ≤ M * ∑ i, ∑ a, |v i a|
  rw [← hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ a, M * |v i a| := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (slot p X h hb hx i a) (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by simp only [Finset.mul_sum]

theorem direction_column {I A J : Type} [Fintype I] [Fintype A]
    (v : I → A → ℝ) (w : J → I → ℝ) (H : J → A → ℝ) (j : J) :
    direction v (Noise.column w H) j = ∑ i, w j i * (∑ a, v i a * H j a) := by
  simp only [direction,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Noise.column,
    Finset.mul_sum,mul_left_comm (w j _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
