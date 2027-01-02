module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Series
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.NatAntidiagonal

/-! Cauchy products of two absolutely convergent responses under a continuous bilinear contraction. The coefficient bound is geometric with an explicit common rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter Finset
open Acceleration.Start.Transfer
open scoped Classical Topology NNReal

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → V} {g : ℝ → W} {h : ℝ → Y} {C : V →L[ℝ] W →L[ℝ] Y}
    {K L s : ℝ} {ρ : ℝ≥0}

theorem contraction (hC : ‖C‖ ≤ 1) (x : V) (y : W) :
    ‖C x y‖ ≤ ‖x‖ * ‖y‖ :=
  ((C x).le_opNorm y).trans (mul_le_mul_of_nonneg_right
    ((C.le_of_opNorm_le hC x).trans_eq (one_mul _)) (norm_nonneg _))

def paired (C : V →L[ℝ] W →L[ℝ] Y) (p : ℕ → V) (q : ℕ → W) (n : ℕ) :=
  ∑ j ∈ antidiagonal n, C (p j.1) (q j.2)

theorem paired_bound (hC : ‖C‖ ≤ 1) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {p : ℕ → V} {q : ℕ → W} (hp : ∀ k, ‖p k‖ ≤ K^(k+1)) (hq : ∀ k, ‖q k‖ ≤ L^(k+1))
    (n : ℕ) : ‖paired C p q n‖ ≤ (2*(K*L))^(n+1) := by
  have hk := zero_le_one.trans hK
  have hl := zero_le_one.trans hL
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (K*L)^(n+1))
    fun j hj => ?_).trans ?_)
  · rw [mul_pow]
    have hj' : j.1 + j.2 = n := mem_antidiagonal.mp hj
    exact (contraction hC _ _).trans
      (mul_le_mul ((hp _).trans (pow_le_pow_right₀ hK (by omega)))
        ((hq _).trans (pow_le_pow_right₀ hL (by omega))) (norm_nonneg _) (by positivity))
  rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,mul_pow 2]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (n+1).lt_two_pow_self.le

theorem paired_sum [CompleteSpace Y] (hC : ‖C‖ ≤ 1)
    {p : ℕ → V} {q : ℕ → W} {x : V} {y : W}
    (hp : HasSum p x) (hq : HasSum q y)
    (ha : Summable fun n => ‖p n‖) (hb : Summable fun n => ‖q n‖) :
    HasSum (paired C p q) (C x y) := by
  let t := fun j : ℕ × ℕ => C (p j.1) (q j.2)
  have ht : Summable t :=
    Summable.of_norm_bounded
      (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (fun j => contraction hC _ _)
  have hs : HasSum t (C x y) := by
    have he : HasSum (fun j => C (p j) y) (∑' j, t j) :=
      ht.hasSum.prod_fiberwise (fun j => hq.mapL (C (p j)))
    exact he.unique (hp.mapL (C.flip y)) ▸ ht.hasSum
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hs).sigma
    (fun n => ?_)
  rw [paired,← Finset.sum_finset_coe]
  exact hasSum_fintype _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
