module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Predict a reported input using the relative conditional density of the two compressed marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

namespace Model

def adjustment (k : ℕ) (r δ : ℝ) (o : Y) (i : I) :=
  ratio k r δ (Q.tilt (T.join P) (o,i)) (Q.tilt T o)

def predict (k : ℕ) (r δ : ℝ) (f : I → Direction) (o : Y) :=
  ∑ i, C (Q.conditional T P o i) * Q.adjustment T P k r δ o i * f i

def plain (f : I → Direction) (o : Y) :=
  ∑ i, C (Q.conditional T P o i) * f i

theorem predict_change (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (k : ℕ) (r : ℝ) (f : I → Direction) (o : Y) :
    testNorm k r (Q.predict T P k r δ f o - Q.plain T P f o) ≤
      4*δ * ∑ i, Q.conditional T P o i * testNorm k r (f i) := by
  rw [predict,plain,← sum_sub_distrib,mul_sum]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
  let c := Q.conditional T P o i
  let d := Q.adjustment T P k r δ o i
  have he : testNorm k r (d-1) ≤ 4*δ := ratio_price hδ hd (Q.density_zero _)
  rw [show C c*d*f i-C c*f i = C c*((d-1)*f i) by ring]
  refine (scaled ..).trans ?_
  rw [abs_of_nonneg (Q.conditional_nonneg ..),mul_left_comm (4*δ)]
  exact mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right he (apply_nonneg _ _))) (Q.conditional_nonneg ..)

theorem predict_bound (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (f : I → Direction)
    (hf : ∀ i, testNorm k r (f i) ≤ K) (o : Y) (ho : 0 < Q.charge T o) :
    testNorm k r (Q.predict T P k r δ f o) ≤ 3*K := by
  unfold predict
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ =>
    show testNorm k r _ ≤ Q.conditional T P o i * (3*K) from ?_) ?_)
  · rw [mul_assoc]
    refine (scaled ..).trans ?_
    rw [abs_of_nonneg (Q.conditional_nonneg ..)]
    exact mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
      (mul_le_mul (ratio_bound hδ hd (Q.density_zero _)) (hf i)
        (apply_nonneg _ _) (by norm_num))) (Q.conditional_nonneg ..)
  rw [← sum_mul,Q.conditional_total _ _ _ ho,one_mul]

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
