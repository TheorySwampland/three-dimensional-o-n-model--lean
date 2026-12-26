module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Block

/-! The unweighted second moment of the corrected table at fixed exceptional
positions. This is the common matrix estimate before imposing the shape weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M u q γ : ℝ} {R r : ℕ} {p t : ℤ}
  {E H F : (SpinConfiguration N → ℝ) → ℝ} {J : Type} [DecidableEq J] [Fintype J]
  {X : J → Finset Site} {T B : Finset J} {e : J}
  (h : Input i j ν s w A M R r p E H F)
  (x : Range (slab s w R) A R r p X T e t u)

include h x

omit h in
theorem Range.double :
    Range (slab s w R) A R r p (twice X)
      (univ.filter fun a => twice id a ∈ T) (.inl e) t u := by
  refine ⟨fun a => ?_,x.level,x.lower,x.upper⟩
  cases a with
  | inl j => simpa [portion,twice] using x.positions j
  | inr j => simpa [portion,twice] using x.positions j

omit h x in
theorem count_paid (T : Finset J) (e : J) :
    #(insert (Sum.inl e) (univ.filter fun a => twice id a ∈ T)) ≤ 2 * #T + 1 :=
  (card_insert_le _ _).trans (by rw [two_copies])

omit h x in
theorem charge (hr : 1 ≤ r) (hM : 1 ≤ M) (hj : Fintype.card J ≤ r)
    (hc : 32*cost r ≤ (r:ℝ)^(0.35:ℝ)) (T : Finset J) (e : J) (hu : 0 ≤ u) :
    2^Fintype.card (J ⊕ J) * flat r M *
      (∏ i, rates r M (16*cost r) (univ.filter fun a => twice id a ∈ T) (.inl e) u γ i) ≤
      (r:ℝ)^((0.71:ℝ)*r + (3*pay M)*(T.card+1))*u^γ := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have h₁ : (Fintype.card (J ⊕ J):ℝ) ≤ 2*r := by
    exact_mod_cast (show Fintype.card (J ⊕ J) ≤ 2*r by rw [Fintype.card_sum]; omega)
  have h₂ := count_paid T e
  have h₃ : (#(insert (Sum.inl e) (univ.filter fun a => twice id a ∈ T)):ℝ) ≤ 2*#T+1 :=
    by exact_mod_cast h₂
  rw [rates_prod,univ_inter,card_univ,shade,ite_eq_left (mem_univ _),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← mul_assoc,mul_right_comm _ (flat _ _),← mul_pow,
    show 2*(16*cost r) = 32*cost r by ring]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold cost; positivity) hc _)
      (by unfold flat; positivity)) (by positivity)).trans ?_
  rw [flat,← Real.rpow_mul_natCast hr₀.le,← Real.rpow_add hr₀,← Real.rpow_add hr₀]
  refine Real.rpow_le_rpow_of_exponent_le hr₁ ?_
  have h₄ : 0 ≤ pay M := by unfold pay; positivity
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  unfold pay at *
  nlinarith [Nat.cast_nonneg (α := ℝ) #T,Nat.cast_nonneg (α := ℝ) r]

theorem plain (hm : Mode q γ) (hj : Fintype.card J ≤ r)
    (hc : 32*cost r ≤ (r:ℝ)^(0.35:ℝ)) :
    Schatten.norm q (gram F (restrict (slab s w R) X (Tensor.third H (signalAt i j ν R)))) ≤
      (r:ℝ)^((0.71:ℝ)*r + (3*pay M)*(T.card+1))*u^γ := by
  have h₂ : Fintype.card (J ⊕ J) ≤ 2*r := by rw [Fintype.card_sum]; omega
  have hr := h.region.order
  have hg : 2 ≤ 16*cost r := by linarith [cost_ge hr]
  have he : (Tensor.third H (signalAt i j ν R) : (J → Site) → SpinConfiguration N → ℝ) =
      removed (fun k => k ≤ 3) H (signalAt i j ν R) := funext fun _ => third_eq _ _ _
  rw [he]
  refine le_trans ?_ (charge hr h.prior.positive hj hc T e x.nonneg)
  let U := univ.filter fun a => twice id a ∈ T
  let W := rates r M (16*cost r) U (Sum.inl e) u γ
  have hw : ∀ i, 0 ≤ W i := rates_nonneg x.nonneg (by linarith)
  exact gram_clip hm.two _ h.linear h.zero x.sub hw
    (by have := h.region.order'; positivity : (0:ℝ) < 2*r) (by exact_mod_cast h₂)
    (mean_product h x.double hm.width h₂)
    (fun B hb hs => mixed_block h x.double hm hg Sum.isLeft hb hs)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end
