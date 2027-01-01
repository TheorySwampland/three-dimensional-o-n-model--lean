module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the first mark charge the entire coefficient vector at the product price of its children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J κ : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype κ]
    {k n : ℕ} {r q δ ε η M K : ℝ}
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction}

namespace Scalar

def entrance (κ : Type) [Fintype κ] (M : ℝ) :=
  3*M + Fintype.card κ * (Fintype.card κ * (M*(2*M))*M)

theorem entrance_ge (κ : Type) [Fintype κ] (hm : 1 ≤ M) :
    1 ≤ entrance κ M := by
  have hp := zero_le_one.trans hm
  unfold entrance
  exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) hm)
    (by positivity)

theorem mean_projection (hδ : 0 ≤ δ) (hu : δ ≤ 1/2) (f : I → Direction)
    (y : J) :
    testNorm k r (Q.predict T P k r δ f y) ≤
      3*Q.average T P (fun i => testNorm k r (f i)) y := by
  rw [Model.predict,Model.average,mul_sum]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  refine (scaled ..).trans ?_
  rw [abs_of_nonneg (Q.conditional_nonneg ..),mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right (ratio_bound hδ hu (Q.density_zero _)) (apply_nonneg ..)))
    (Q.conditional_nonneg ..)

end Scalar

namespace Scalar

variable {gate : κ → κ → ℝ} {inside : κ → J → ℝ}
    {H : κ → κ → Direction} {F : κ → J → Direction}
    {a b : κ → Direction}

theorem first_price (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η) (hm : 1 ≤ M)
    (h : Perturbation k r M δ gate inside H F)
    (hb : ∀ i, testNorm k r (b i) ≤ M * D.mass k r f)
    (ha : ∀ i, testNorm k r (a i-b i) ≤ δ * D.mass k r f + η)
    (hc : E.mean (Q.average T P (fun i => testNorm k r (f i))) ≤ M * D.mass k r f + η) :
    E.mass k r (predicted Q T P k r δ H F a f) ≤
      entrance κ M * (D.mass k r f + η) := by
  let μ := D.mass k r f
  have hμ : 0 ≤ μ := D.mass_pos ..
  have hp := zero_le_one.trans hm
  have he' : M*μ+η ≤ M*(μ+η) := by linarith only [le_mul_of_one_le_left he hm]
  have hx (i : κ) : testNorm k r (a i) ≤ 2*M*(μ+η) := by
    have ht := map_add_le_add (testNorm k r) (a i-b i) (b i)
    rw [sub_add_cancel] at ht
    refine ht.trans ((add_le_add (ha i) (hb i)).trans ?_)
    change δ*μ + η + M*μ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hu hμ,le_mul_of_one_le_left hμ hm,
      le_mul_of_one_le_left he hm,he,hμ]
  have hj (i) : testNorm k r (∑ j, H i j*a j) ≤ Fintype.card κ * (M*(2*M*(μ+η))) :=
    (map_sum_le_sum ..).trans ((sum_le_sum fun j _ =>
      (map_mul_le_mul _ _ _).trans (mul_le_mul (h.fixed i j) (hx j)
        (apply_nonneg ..) hp)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
  let c := Fintype.card κ * ((Fintype.card κ * (M*(2*M*(μ+η))))*M)
  have hpart (y : J) : testNorm k r (part H F a y) ≤ c := by
    unfold part
    exact (map_sum_le_sum ..).trans ((sum_le_sum fun i _ =>
      (map_mul_le_mul _ _ _).trans (mul_le_mul (hj i) (h.first i y)
        (apply_nonneg ..) ((apply_nonneg ..).trans (hj i)))).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul]))
  let v := Q.average T P (fun i => testNorm k r (f i))
  refine le_trans (b := E.mean (fun y => 3*v y + c)) (E.mean_mono fun y =>
    (map_sub_le_add _ _ _).trans (add_le_add (mean_projection hd hu f _) (hpart y))) ?_
  have hh : E.mean (fun y => 3*v y+c) = 3*E.mean v+c := by
    simp only [Charge.mean,mul_add,sum_add_distrib,← sum_mul,E.total,one_mul,mul_sum]
    exact congrArg (·+c) (sum_congr rfl fun _ _ => mul_left_comm ..)
  rw [hh]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hc.trans he') (by norm_num : (0:ℝ) ≤ 3))
    le_rfl).trans_eq ?_
  unfold c μ entrance
  ring

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
