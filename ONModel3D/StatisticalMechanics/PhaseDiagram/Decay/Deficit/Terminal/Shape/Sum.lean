module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Shape.Label

/-! Sum the positive Gram matrix by the exponential number of exceptional labels.
The remaining margin in the order exponent covers this final count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far

open Finset MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M u q γ : ℝ} {R r L : ℕ} {p t : ℤ}
  {E H F : (SpinConfiguration N → ℝ) → ℝ} {J : Type} [DecidableEq J] [Fintype J]
  {X : J → Finset Site} {D : Finset Site}

theorem weighted_tame (x : J → ↥D) :
    Ladder.Walk.Tame ν.toMeasure
      (weighted D A L R r p X (Tensor.third H (signalAt i j ν R)) x) := by
  have hc : Continuous (weighted D A L R r p X (Tensor.third H (signalAt i j ν R)) x) := by
    unfold weighted restrict clip
    split_ifs
    · refine continuous_const.mul ?_
      unfold Tensor.third Tensor.corrected
      exact continuous_finsetSum _ fun _ _ => (continuous_finsetProd _ fun _ _ =>
        Mirror.signal_continuous i j ν R _).mul_const _
    · exact continuous_const
  have ht := Deficit.Subspace.continuous_bound hc
  exact ⟨hc.aestronglyMeasurable,ht.bound⟩

theorem shape_product {m : ℕ} (hr : 1 ≤ r) (hu : 0 < u) (C : ℝ) (γ : ℝ) :
    (allowance r m C * ((r:ℝ)^((0.71:ℝ)*r+C*(m+1)) * u^γ))^(1/2:ℝ) =
      (r:ℝ)^((0.36:ℝ)*r) * u^(γ/2) := by
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  rw [← mul_assoc,allowance,← Real.rpow_add hr₀,Real.mul_rpow (by positivity)
    (by positivity),← Real.rpow_mul hr₀.le,← Real.rpow_mul hu.le]
  congr 2 <;> ring

theorem final_count (hr : 1 ≤ r) (hc : 2 ≤ (r:ℝ)^(0.01:ℝ)) {k : ℕ} (hk : k ≤ r) :
    2^k * (r:ℝ)^((0.36:ℝ)*r) ≤ (r:ℝ)^((0.37:ℝ)*r) := by
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  refine (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
      (pow_le_pow_left₀ (by norm_num) hc _))
    (by positivity : 0 ≤ (r:ℝ)^((0.36:ℝ)*r))).trans_eq ?_
  rw [← Real.rpow_mul_natCast hr₀.le,← Real.rpow_add hr₀]
  congr 1
  ring

theorem sum (h : Center.Input i j ν s w A M R r p E H F)
    (hF : Positive ν.toMeasure F)
    (hm : Center.Mode q γ) (hc : Absorbs (slab s w R) A (3*Center.pay M) L R r p)
    (hj : Fintype.card J ≤ r)
    (hco : 32*Center.cost r ≤ (r:ℝ)^(0.35:ℝ)) (h₂ : 2 ≤ (r:ℝ)^(0.01:ℝ))
    (hX : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (hu : 1/R ≤ u) (hu' : u ≤ 1)
    (e : J) (hi : ∀ x ∈ X e, x 0 ∈ levels t u R) :
    Schatten.norm q (gram F (weighted (slab s w R) A L R r p X
      (Tensor.third H (signalAt i j ν R)))) ^ (1/2:ℝ) ≤
      (r:ℝ)^((0.37:ℝ)*r) * u^(γ/2) := by
  have hq : 1 < q := by linarith [hm.two]
  have hr := h.region.order
  have hR := (by norm_num : 1 ≤ 16).trans h.region.radius
  have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  let D := slab s w R
  let Z := Tensor.third H (signalAt i j ν R) (ι := J)
  let Y := weighted D A L R r p X Z
  let f := label (J := J) D A R r p
  have hps : (gram F Y).PosSemidef := hF.psd _ Y (fun x => weighted_tame x)
  have h₁ (T : Finset J) : Schatten.norm q (Schatten.rowPart f T
      (Schatten.columnPart f T (gram F Y))) ^ (1/2:ℝ) ≤
      (r:ℝ)^((0.36:ℝ)*r) * u^(γ/2) := by
    have hT : Center.Range D A R r p (layer D A R r p X T) T e t u :=
      ⟨fun _ => inter_subset_right,fun _ hx => hi _ (mem_inter.mp hx).1,hu,hu'⟩
    have h₀ := (block hF hq hc hj hX T Z).trans (mul_le_mul_of_nonneg_left
      (Center.plain h hT hm hj hco) allowance_nonneg)
    exact (Real.rpow_le_rpow (Schatten.norm_nonneg _ _) h₀
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (shape_product hr hu₀ _ _)
  refine (Schatten.norm_le_sum_part hq.le hps f).trans ((sum_le_sum fun T _ => h₁ T).trans ?_)
  rw [sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (final_count hr h₂ hj) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far
end
