module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Count

/-! Paths with two marks and the word of one leg pair and one mark pair. The word is four times the path through both marks, plus the ring of the two marks behind the leg pair. At smaller radii the path is therefore at most a quarter of the full word, and at full radii the word is at most four paths plus the product of the ring and the leg pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge (response)
open Bridge.Sector (residual)
open Bridge.Chain.Signed (seen follow follow_double seen_zero)
open Bridge.Occupation (double)
open Long.Cone.Order (start walk stop hop load load_walk measurable_hop measurable_stop)
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E) {q : I → ℝ} {F : Reading I}
  {σ τ φ ψ : I → ℝ≥0∞}


omit [Fintype I] in
theorem double_eq (x : I) : (double x : I → ℕ) = Pi.single x 1+Pi.single x 1 := by
  funext i
  simp only [double,Bridge.Occupation.unit,Pi.add_apply,Pi.single_apply]

/-- The path from a to b through x and then y, relative to the vacuum. -/
def through (q : I → ℝ) (a x y b : I) : ℝ≥0∞ :=
  act (bare g a x) (act (bare g x y) (act (bare g y b) (Z g))) q / Z g q

/-- Two marked legs and one leg pair, read as paths. -/
theorem seen_paths (hq : 0 ≤ q) (a x y b : I) :
    seen g (Pi.single a 1+double y) (Pi.single b 1+double x) q =
      4*act (bare g a x) (act (bare g x y) (act (bare g y b) (Z g))) q+
        2*act (bare g y x) (act (bare g y x) (act (bare g a b) (Z g))) q := by
  have hZ := measurable_Z g
  have one (c d : I) ⦃r : I → ℝ⦄ (hr : 0 ≤ r) : seen g (Pi.single c 1) (Pi.single d 1) r = act (bare g c d) (Z g) r := by
    have h := follow g hr c 0 (Pi.single d 1)
    rw [zero_add] at h
    rw [h,Finset.sum_eq_single d (fun e _ he => by rw [Pi.single_eq_of_ne he,Nat.cast_zero,zero_mul])
      fun h => absurd (Finset.mem_univ _) h,Pi.single_eq_same,Nat.cast_one,one_mul,tsub_self,seen_zero]
  have two (P : I → ℕ) (c d e : I) ⦃r : I → ℝ⦄ (hr : 0 ≤ r) : seen g (P+Pi.single c 1) (Pi.single d 1+Pi.single e 1) r =
      act (bare g c d) (seen g P (Pi.single e 1)) r+act (bare g c e) (seen g P (Pi.single d 1)) r := by
    rw [follow g hr c P]
    simp only [Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    have h (u v : I) : ∑ f, ((Pi.single u 1 : I → ℕ) f : ℝ≥0∞)*act (bare g c f) (seen g P (Pi.single u 1+Pi.single v 1-Pi.single f 1)) r =
        act (bare g c u) (seen g P (Pi.single v 1)) r := by
      rw [Finset.sum_eq_single u (fun e _ he => by rw [Pi.single_eq_of_ne he,Nat.cast_zero,zero_mul])
        fun h => absurd (Finset.mem_univ _) h,Pi.single_eq_same,Nat.cast_one,one_mul,add_tsub_cancel_left]
    rw [h d e]
    have h' := h e d
    rw [add_comm (Pi.single e 1 : I → ℕ)] at h'
    rw [h']
  have cong (c d : I) {F H : Reading I} (h : ∀ r, 0 ≤ r → F r = H r) ⦃r : I → ℝ⦄ (hr : 0 ≤ r) :
      act (bare g c d) F r = act (bare g c d) H r := Marks.congr _ hr fun s h₀ _ => h s h₀
  have m₁ (c d : I) : Measurable (act (bare g c d) (Z g)) := measurable_act _ hZ
  have m₂ (c d c' d' : I) : Measurable (act (bare g c d) (act (bare g c' d') (Z g))) := measurable_act _ (m₁ c' d')
  have hdy : (Pi.single a 1+double y : I → ℕ) = Pi.single a 1+Pi.single y 1+Pi.single y 1 := by rw [double_eq,add_assoc]
  have hdx : (Pi.single b 1+double x : I → ℕ) = Pi.single b 1+(Pi.single x 1+Pi.single x 1) := by rw [double_eq]
  -- one leg of y closes at b or at one of the two legs of x
  have h₁ : seen g (Pi.single a 1+double y) (Pi.single b 1+double x) q =
      act (bare g y b) (seen g (Pi.single a 1+Pi.single y 1) (Pi.single x 1+Pi.single x 1)) q+
        2*act (bare g y x) (seen g (Pi.single a 1+Pi.single y 1) (Pi.single b 1+Pi.single x 1)) q := by
    rw [hdy,hdx,follow g hq y]
    simp only [Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    have h (u : I) (v : I → ℕ) : ∑ f, ((Pi.single u 1 : I → ℕ) f : ℝ≥0∞)*act (bare g y f) (seen g (Pi.single a 1+Pi.single y 1)
        (Pi.single u 1+v-Pi.single f 1)) q = act (bare g y u) (seen g (Pi.single a 1+Pi.single y 1) v) q := by
      rw [Finset.sum_eq_single u (fun e _ he => by rw [Pi.single_eq_of_ne he,Nat.cast_zero,zero_mul])
        fun h => absurd (Finset.mem_univ _) h,Pi.single_eq_same,Nat.cast_one,one_mul,add_tsub_cancel_left]
    have e : (Pi.single b 1+(Pi.single x 1+Pi.single x 1) : I → ℕ) = Pi.single x 1+(Pi.single b 1+Pi.single x 1) := by
      rw [add_left_comm]
    rw [h b,e,h x,two_mul]
  have h₂ ⦃r : I → ℝ⦄ (hr : 0 ≤ r) : seen g (Pi.single a 1+Pi.single y 1) (Pi.single x 1+Pi.single x 1) r =
      2*act (bare g y x) (act (bare g a x) (Z g)) r := by
    rw [two _ _ _ _ hr,← two_mul,cong y x (one a x) hr]
  have h₃ ⦃r : I → ℝ⦄ (hr : 0 ≤ r) : seen g (Pi.single a 1+Pi.single y 1) (Pi.single b 1+Pi.single x 1) r =
      act (bare g y b) (act (bare g a x) (Z g)) r+act (bare g y x) (act (bare g a b) (Z g)) r := by
    rw [two _ _ _ _ hr,cong y b (one a x) hr,cong y x (one a b) hr]
  rw [h₁,cong y b h₂ hq,cong y x h₃ hq,act_scale _ (m₂ _ _ _ _),act_add _ (m₂ _ _ _ _)]
  have e₁ : act (bare g y b) (act (bare g y x) (act (bare g a x) (Z g))) q =
      act (bare g a x) (act (bare g x y) (act (bare g y b) (Z g))) q := by
    rw [act_comm (bare g y x) (bare g a x) hZ,act_comm (bare g y b) (bare g a x) (m₁ y x),act_comm (bare g y b) (bare g y x) hZ,
      Site.bare_flip g y x (m₁ y b)]
  have e₂ : act (bare g y x) (act (bare g y b) (act (bare g a x) (Z g))) q =
      act (bare g a x) (act (bare g x y) (act (bare g y b) (Z g))) q := by
    rw [act_comm (bare g y x) (bare g y b) (m₁ a x),e₁]
  rw [e₁,e₂]
  ring

/-- The path through two marks is at most a quarter of the full word. -/
theorem through_le (hq : 0 ≤ q) (hQ : q ≤ 1) (a x y b : I) :
    4*through g q a x y b ≤ ENNReal.ofReal (residual g 1 (Pi.single a 1+double y) (Pi.single b 1+double x)) := by
  have h := seen_paths g hq a x y b
  have hz := (Z_pos g q).ne'
  have ht := Z_top g q
  have h₁ : 4*act (bare g a x) (act (bare g x y) (act (bare g y b) (Z g))) q ≤
      Z g q*ENNReal.ofReal (residual g 1 (Pi.single a 1+double y) (Pi.single b 1+double x)) := by
    refine (le_self_add.trans h.ge).trans ?_
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Bridge.Sector.residual_mono g hQ _ _)) _
  rw [through,← mul_div_assoc,ENNReal.div_le_iff hz ht,mul_comm (ENNReal.ofReal _)]
  exact h₁

/-- The double response as two paths. -/
theorem seen_ring (hq : 0 ≤ q) (x y : I) :
    seen g (double y) (double x) q = 2*act (bare g y x) (act (bare g y x) (Z g)) q := by
  have h := follow_double g hq y 0 (double x)
  rw [zero_add] at h
  have e : (Pi.single x 1+Pi.single x 1-Pi.single x 1 : I → ℕ) = Pi.single x 1 := add_tsub_cancel_right _ _
  rw [h]
  simp only [double_eq x]
  rw [Finset.sum_eq_single x,Finset.sum_eq_single x]
  · rw [e,tsub_self,seen_zero]
    simp
  · intro d _ hd
    rw [e,Pi.single_eq_of_ne hd,mul_zero,Nat.cast_zero,zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro d _ hd
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Pi.add_apply,Pi.single_eq_of_ne hd,add_zero,zero_mul,Nat.cast_zero,zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- At full radii the word is at most four paths and the ring times the leg pair. -/
theorem word_through (a x y b : I) : ENNReal.ofReal (residual g 1 (Pi.single a 1+double y) (Pi.single b 1+double x)) ≤
    4*through g 1 a x y b+ENNReal.ofReal (residual g 1 (double y) (double x))*ENNReal.ofReal (response g 1 a b) := by
  have hz := (Z_pos g 1).ne'
  have ht := Z_top g 1
  have hZ := measurable_Z g
  have h := seen_paths g zero_le_one a x y b
  have h₁ : act (bare g y x) (act (bare g y x) (act (bare g a b) (Z g))) 1 ≤
      ENNReal.ofReal (response g 1 a b)*act (bare g y x) (act (bare g y x) (Z g)) 1 := by
    rw [← act_scale _ (measurable_act _ hZ)]
    refine act_mono le_rfl zero_le_one le_rfl fun r hr hu => ?_
    rw [← act_scale _ hZ]
    refine act_mono le_rfl hr hu fun s hs hu' => ?_
    rw [Long.Cone.Order.act_vacuum g hs]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Bridge.response_mono g hu' a b)) _
  have h₂ := seen_ring g (q := 1) zero_le_one x y
  have h₃ : Z g 1*ENNReal.ofReal (residual g 1 (Pi.single a 1+double y) (Pi.single b 1+double x)) ≤
      4*act (bare g a x) (act (bare g x y) (act (bare g y b) (Z g))) 1+
        ENNReal.ofReal (response g 1 a b)*(Z g 1*ENNReal.ofReal (residual g 1 (double y) (double x))) := by
    refine h.le.trans (add_le_add_right ?_ _)
    refine (mul_le_mul_right h₁ 2).trans_eq ?_
    change _ = _*seen g (double y) (double x) 1
    rw [h₂]
    ring
  have h₄ := ENNReal.div_le_div_right h₃ (Z g 1)
  rw [ENNReal.add_div,mul_div_assoc 4,← through] at h₄
  refine le_trans (le_of_eq ?_) (h₄.trans (add_le_add_right (le_of_eq ?_) _))
  · rw [mul_comm,mul_div_assoc,ENNReal.div_self hz ht,mul_one]
  · rw [mul_left_comm,mul_comm (Z g 1),mul_div_assoc,ENNReal.div_self hz ht,mul_one,mul_comm]

/-- A load with two marks as a sum over its sites. -/
theorem load_two (hq : 0 ≤ q) : load g σ [φ,ψ] τ q =
    ∑ a, σ a*∑ x, φ x*∑ y, ψ y*∑ b, τ b*through g q a x y b := by
  have hZ := measurable_Z g
  have m₁ (c d : I) : Measurable (act (bare g c d) (Z g)) := measurable_act _ hZ
  have m₂ (c d c' d' : I) : Measurable (act (bare g c d) (act (bare g c' d') (Z g))) := measurable_act _ (m₁ c' d')
  have s₁ (c y : I) : act (bare g c y) (stop g τ (Z g) y) = fun r => ∑ b, τ b*act (bare g c y) (act (bare g y b) (Z g)) r := by
    funext r
    change act (bare g c y) (fun s => ∑ b, τ b*act (bare g y b) (Z g) s) r = _
    rw [Marks.act_sum _ Finset.univ (fun b _ => (m₁ y b).const_mul _)]
    exact Finset.sum_congr rfl fun b _ => act_scale _ (m₁ y b) _ _
  have s₂ (c x : I) (r : I → ℝ) : act (bare g c x) (hop g ψ (stop g τ (Z g)) x) r =
      ∑ y, ψ y*∑ b, τ b*act (bare g c x) (act (bare g x y) (act (bare g y b) (Z g))) r := by
    change act (bare g c x) (fun s => ∑ y, ψ y*act (bare g x y) (stop g τ (Z g) y) s) r = _
    have hm (y : I) : Measurable fun r => ∑ b, τ b*act (bare g x y) (act (bare g y b) (Z g)) r :=
      Finset.measurable_sum _ fun b _ => (m₂ x y y b).const_mul _
    simp only [s₁]
    rw [Marks.act_sum _ Finset.univ (fun y _ => (hm y).const_mul _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [act_scale _ (hm y),Marks.act_sum _ Finset.univ (fun b _ => (m₂ x y y b).const_mul _)]
    exact congrArg _ (Finset.sum_congr rfl fun b _ => act_scale _ (m₂ x y y b) _ _)
  rw [load_walk g hq]
  change (∑ a, σ a*∑ x, φ x*act (bare g a x) (hop g ψ (stop g τ (Z g)) x) q)/Z g q = _
  simp only [s₂,through,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
