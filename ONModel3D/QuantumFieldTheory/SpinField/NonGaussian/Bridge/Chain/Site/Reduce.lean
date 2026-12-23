module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Shift

/-! Open the legs at a site behind an arbitrary path operator. All series reduce to the source with no prescribed leg behind a longer operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {a ψ b : I → ℝ} {f f' : Count → ℝ} {k : Kernel I} {c : ℝ≥0∞} {R F G H : Reading I}

/-- A geometrically bounded family of numbers. -/
def Slow (f : Count → ℝ) : Prop :=
  ∃ c A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧ ∀ t, |f t| ≤ c * rate A B D t

theorem Slow.fine (hf : Slow f) (h p : ℝ) : Fine h p f := by
  obtain ⟨c,A,B,D,hA,hB,hD,hh⟩ := hf
  exact fine_of_le hA hB hD hh

theorem Slow.of_le (hf : Slow f) (h : ∀ t, |f' t| ≤ f t) : Slow f' := by
  obtain ⟨c,A,B,D,hA,hB,hD,hh⟩ := hf
  exact ⟨c,A,B,D,hA,hB,hD,fun t => (h t).trans ((le_abs_self _).trans (hh t))⟩

/-- The value of a word behind the operator k. -/
abbrev behind (a ψ b : I → ℝ) (k : Kernel I) (P N : I → ℕ) (t : Count) : ℝ :=
  nu g (act k (word g a ψ b t.1 t.2.1 t.2.2 P N))

variable {g} (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b)
include ha hψ hb

theorem act_top (hk : Capped g k c) (hc : c ≠ ∞) (t : Count) (P N : I → ℕ) :
    act k (word g a ψ b t.1 t.2.1 t.2.2 P N) 1 / Z g 1 ≠ ∞ :=
  (hk.act (word_below g ha hψ hb t P N)).top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)

theorem behind_slow (hk : Capped g k c) (hc : c ≠ ∞) (P N : I → ℕ) :
    Slow (behind g a ψ b k P N) := by
  refine ⟨c.toReal,mass a,mass b,mass ψ,mass_nonneg ha,mass_nonneg hb,mass_nonneg hψ,fun t => ?_⟩
  rw [abs_of_nonneg nu_nonneg]
  refine ((hk.act (word_below g ha hψ hb t P N)).nu_le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (rate_nonneg (mass_nonneg ha) (mass_nonneg hb) (mass_nonneg hψ) t),mul_comm]

omit [Fintype I] ha hψ hb in
/-- An operator is additive on two weighted readings. -/
theorem act_two (m n : ℕ) (hF : Measurable F) (hG : Measurable G)
    (h : ∀ r, 0 ≤ r → R r = m * F r + n * G r) :
    act k R 1 = m * act k F 1 + n * act k G 1 := by
  rw [← act_scale k hF,← act_scale k hG,← act_add k (hF.const_mul _)]
  exact Marks.congr k zero_le_one fun r hr _ => h r hr

theorem behind_first (hk : Capped g k c) (hc : c ≠ ∞) (x : I) (t : Count) :
    behind g a ψ b k 0 (Pi.single x 1) t =
      t.1 * behind g a ψ b (cat k (mix g (spot x) a)) 0 0 (t.1-1,t.2) +
      2 * (t.2.2 * (t.2.1 *
        behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 0 (t.1,t.2.1-1,t.2.2-1))) := by
  obtain ⟨d,hd,hD⟩ := capped_arm g (ψ := ψ) (spot_nonneg x) hb
  have h₁ : act k (first g a ψ b t.1 t.2.1 t.2.2 x) 1 =
      t.1 * act (cat k (mix g (spot x) a)) (zeroth g a ψ b (t.1-1) t.2.1 t.2.2) 1 +
      (2*t.2.2*t.2.1 : ℕ) * act (cat k (arm g (spot x) ψ b))
        (zeroth g a ψ b t.1 (t.2.1-1) (t.2.2-1)) 1 := by
    rw [act_cat _ _ (measurable_word ..),act_cat _ _ (measurable_word ..)]
    exact act_two _ _ (measurable_act _ (measurable_word ..)) (measurable_act _ (measurable_word ..))
      fun r hr => by rw [first_eq g a ψ b _ _ _ x hr]; push_cast; rfl
  have t₁ := act_top ha hψ hb (hk.cat (capped_mix (spot_nonneg x) ha))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) (t.1-1,t.2) 0 0
  have t₂ := act_top ha hψ hb (hk.cat hD) (ENNReal.mul_ne_top hd hc) (t.1,t.2.1-1,t.2.2-1) 0 0
  rw [behind,nu,h₁,ENNReal.add_div,mul_div_assoc,mul_div_assoc,ENNReal.toReal_add
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) t₁) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) t₂),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  push_cast
  simp only [behind,nu]
  ring

theorem behind_second (hk : Capped g k c) (hc : c ≠ ∞) (x : I) (t : Count) :
    behind g a ψ b k 0 (Pi.single x 1 + Pi.single x 1) t =
      t.1 * behind g a ψ b (cat k (mix g (spot x) a)) 0 (Pi.single x 1) (t.1-1,t.2) +
      2 * (t.2.2 * (t.2.1 *
        behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 (Pi.single x 1) (t.1,t.2.1-1,t.2.2-1))) +
      2 * (t.2.2 * behind g a ψ b (cat k (ring g x ψ)) 0 0 (t.1,t.2.1,t.2.2-1)) := by
  obtain ⟨d,hd,hD⟩ := capped_arm g (ψ := ψ) (spot_nonneg x) hb
  obtain ⟨e,he,hE⟩ := capped_ring g x (ψ := ψ)
  let F : Reading I := fun r => t.1 * act (mix g (spot x) a)
      (first g a ψ b (t.1-1) t.2.1 t.2.2 x) r + (2*t.2.2*t.2.1 : ℕ) *
        act (arm g (spot x) ψ b) (first g a ψ b t.1 (t.2.1-1) (t.2.2-1) x) r
  have m₁ : Measurable (act (mix g (spot x) a) (first g a ψ b (t.1-1) t.2.1 t.2.2 x)) :=
    measurable_act _ (measurable_word ..)
  have m₂ : Measurable (act (arm g (spot x) ψ b) (first g a ψ b t.1 (t.2.1-1) (t.2.2-1) x)) :=
    measurable_act _ (measurable_word ..)
  have h₁ : act k (second g a ψ b t.1 t.2.1 t.2.2 x) 1 =
      t.1 * act (cat k (mix g (spot x) a)) (first g a ψ b (t.1-1) t.2.1 t.2.2 x) 1 +
      (2*t.2.2*t.2.1 : ℕ) * act (cat k (arm g (spot x) ψ b))
        (first g a ψ b t.1 (t.2.1-1) (t.2.2-1) x) 1 +
      (2*t.2.2 : ℕ) * act (cat k (ring g x ψ)) (zeroth g a ψ b t.1 t.2.1 (t.2.2-1)) 1 := by
    have hF : Measurable F := (m₁.const_mul _).add (m₂.const_mul _)
    have hh := act_two (k := k) (R := second g a ψ b t.1 t.2.1 t.2.2 x) (F := F)
      (G := act (ring g x ψ) (zeroth g a ψ b t.1 t.2.1 (t.2.2-1))) 1 (2*t.2.2) hF
      (measurable_act _ (measurable_word ..)) fun r hr => by
        rw [second_eq g a ψ b _ _ _ x hr]
        simp only [F]
        push_cast
        rw [one_mul]
    rw [act_cat _ _ (measurable_word ..),act_cat _ _ (measurable_word ..),
      act_cat _ _ (measurable_word ..),← act_two (k := k) (R := F) _ _ m₁ m₂ fun _ _ => rfl,hh,
      Nat.cast_one,one_mul]
  have t₁ := act_top ha hψ hb (hk.cat (capped_mix (spot_nonneg x) ha))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) (t.1-1,t.2) 0 (Pi.single x 1)
  have t₂ := act_top ha hψ hb (hk.cat hD) (ENNReal.mul_ne_top hd hc) (t.1,t.2.1-1,t.2.2-1) 0
    (Pi.single x 1)
  have t₃ := act_top ha hψ hb (hk.cat hE) (ENNReal.mul_ne_top he hc) (t.1,t.2.1,t.2.2-1) 0 0
  have u₁ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top t.1) t₁
  have u₂ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2*t.2.2*t.2.1)) t₂
  have u₃ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2*t.2.2)) t₃
  rw [behind,nu,h₁,ENNReal.add_div,ENNReal.add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨u₁,u₂⟩) u₃,ENNReal.toReal_add u₁ u₂,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  push_cast
  simp only [behind,nu]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
