module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Total

/-! A record for one colour has the original expansion as its
multiplicity marginal, and every occupied bond is open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian.Bridge (Graph)
open Stress.Fixed.Gap.Arm.Tail
open MeasureTheory StatisticalMechanics.PhaseDiagram Classical
open scoped ENNReal

variable {I E : Type}

def mask (c : Fin 2) (b : E → Bool) : Mask E :=
  fun i e => if i = c then some (b e) else none

variable [Fintype E] (g : Graph I E) (q : I → ℝ) (c : Fin 2) (n : Config E)

theorem coins_mask (b : E → Bool) (η : I → Spin 2) :
    coins g q (mask c b) n η =
      ∏ e, gate (some (b e)) (n c e) (argument g q η c e) := by
  fin_cases c <;> simp [coins,mask,Fin.prod_univ_two,gate]

theorem slice_marginal (η : I → Spin 2) :
    (∑ b, slice g q (mask c b) n η) = slice g q (blank E) n η := by
  simp only [slice_eq,coins_mask,← Finset.mul_sum]
  rw [FK.sum_choice (fun e b => gate (some b) (n c e) (argument g q η c e))]
  simp only [gate_sum,Finset.prod_const_one]
  simp [coins,blank,gate]

variable [Fintype I]

theorem joint_marginal :
    (∑ b, joint g q (mask c b) n) = joint g q (blank E) n := by
  unfold joint
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => slice_nonneg g q (mask c b) n)]
  have hi (b) : Integrable (slice g q (mask c b) n) (spinProduct 2 I) :=
    (continuous_slice g q (mask c b) n).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun b _ => hi b)]
  simp only [slice_marginal]

theorem joint_support (b : E → Bool) (h : joint g q (mask c b) n ≠ 0) (e : E)
    (he : 0 < n c e) : b e = true := by
  by_contra hb
  have hz (η) : coins g q (mask c b) n η = 0 := by
    rw [coins_mask]
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [gate,Bool.eq_false_iff.mpr hb,he.ne']
  apply h
  simp [joint,slice_eq,hz]

variable [DecidableEq I] {q} (B S : I → Prop)

theorem across_le (hq : 0 ≤ q) :
    (if Across g B S (fun e => decide (0 < n c e)) then weight g q n else 0) ≤
      ∑ b ∈ Finset.univ.filter (Across g B S), joint g q (mask c b) n := by
  split
  · rename_i h
    rw [← joint_blank g hq,← joint_marginal g q c n,Finset.sum_filter]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : joint g q (mask c b) n = 0
    · exact hb.le.trans zero_le
    obtain ⟨x,y,hx,hy,hxy⟩ := h
    have hc : Across g B S b := ⟨x,y,hx,hy,fun τ ht => hxy τ
      (fun e he => ht e (joint_support g q c n b hb e (of_decide_eq_true he)))⟩
    rw [ite_eq_left hc]
  · exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end
