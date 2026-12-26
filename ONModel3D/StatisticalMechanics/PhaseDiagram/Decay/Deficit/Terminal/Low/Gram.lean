module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Block

/-! The two-column estimate through order three against the unweighted posterior,
before Cauchy with the kept event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r k : ℕ} {A s w K u C : ℝ} {p t : ℤ} {J : Type} [Fintype J] [DecidableEq J]
  {X : J → Finset Site} {E : (SpinConfiguration N → ℝ) → ℝ}

theorem low_count (hr : 216 ≤ r) (hK : 1 ≤ K) (hk : k ≤ 6) :
    2^k * (6*(r:ℝ)^(2*K))^k ≤ (r:ℝ)^(12*K+6) := by
  have hr' : (216:ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (1:ℝ) ≤ r := by linarith
  have hr₀ := zero_lt_one.trans_le hr₁
  rw [← mul_pow,← mul_assoc]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)*6 ≤ r)
      (by positivity : 0 ≤ (r:ℝ)^(2*K))) k).trans ?_
  rw [mul_comm,← Real.rpow_add_one hr₀.ne',← Real.rpow_mul_natCast hr₀.le]
  have hk' : (k:ℝ) ≤ 6 := by exact_mod_cast hk
  exact Real.rpow_le_rpow_of_exponent_le hr₁ (by nlinarith)

theorem low_gram (h : Setting β ν i j) (hh : Region s w A R r p)
    (hz : Prior i j ν A K R r) (hL : LowBound i j ν R (ahead (slab s w R) A R r p) E C)
    (hE : LinearOn E (signalAt i j ν R)) (h₀ : E (fun _ => 0) = 0)
    (h₁ : E (fun _ => 1) = 1) (hC : 1 ≤ C) (h₃ : Fintype.card J ≤ 3)
    (hX : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (e : J) (hi : ∀ x ∈ X e, x 0 ∈ levels t u R) :
    Schatten.norm 4 (gram E (restrict (slab s w R) X
      (Tensor.appell (state ν.toMeasure) (signalAt i j ν R)))) ≤
      (r:ℝ)^(12*K+6)*C*u^(1/4:ℝ) := by
  let g := 6*(r:ℝ)^(2*K)
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow hh.order' (by linarith [hz.positive]))
  let w₀ := marked (Sum.inl e : J ⊕ J) (u^(1/4:ℝ)) (fun _ => g)
  have hu₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  have hw₀ : ∀ i, 0 ≤ w₀ i := marked_nonneg (by positivity) (fun _ => zero_le_one.trans hg) _
  have h₆ : Fintype.card (J ⊕ J) ≤ 6 := by rw [Fintype.card_sum]; omega
  have hx (a : J ⊕ J) : twice X a ⊆ ahead (slab s w R) A R r p := by
    cases a <;> exact hX _
  have he : (Tensor.appell (state ν.toMeasure) (signalAt i j ν R) :
      (J → Site) → SpinConfiguration N → ℝ) =
        removed (fun _ => True) (state ν.toMeasure) (signalAt i j ν R) :=
    funext fun _ => appell_eq _ _ _
  rw [he]
  refine (gram_clip (by norm_num : (2:ℝ) ≤ 4) (fun _ => True) hE h₀
    (fun a => (hX a).trans (filter_subset _ _)) hw₀ (by norm_num : (0:ℝ) < 6)
    (by exact_mod_cast h₆)
    (hL.rest h₁ hC hg h₆ hx hu hu' (.inl e) hi)
    (fun B hb _ => fixed_block h hh hz h₆ hx Sum.isLeft hu hu' (.inl e) hi B hb)).trans ?_
  unfold w₀
  rw [marked_full,prod_const,card_univ,← mul_assoc,mul_right_comm _ C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (low_count hh.large hz.positive h₆) (by positivity)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
