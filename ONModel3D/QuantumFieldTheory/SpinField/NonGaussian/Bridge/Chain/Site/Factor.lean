module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Tide

/-! Independent chains factorize in the limit for all windows below a multiple of the base window. The error of each factor is dominated by the deficit in the base windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {U : Ultrafilter ι}

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {g : Graph I E}
  {a ψ b w φ : I → ℝ} {k : Kernel I} {c : ℝ} {F : Reading I} {q : I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem window_le (hc : 0 ≤ c) (h : a ≤ c • w) (i : I) :
    ENNReal.ofReal (a i) ≤ ENNReal.ofReal c * ENNReal.ofReal (w i) :=
  (ENNReal.ofReal_le_ofReal (h i)).trans_eq (ENNReal.ofReal_mul hc)

theorem chain_scale (hc : 0 ≤ c) (hb : b ≤ c • w) (ha : a ≤ c • w) (hF : Measurable F)
    (hq : 0 ≤ q) : act (mix g b a) F q ≤ ENNReal.ofReal c^2 * act (mix g w w) F q := by
  have h₁ := tight_leg g b (window_le hc ha) hF hF hq fun _ _ _ => le_rfl
  have h₂ := tight_leg g w (window_le hc hb) hF hF hq fun _ _ _ => le_rfl
  rw [pow_one] at h₁ h₂
  rw [mix_flip g b w hF] at h₁
  refine h₁.trans ((mul_le_mul_right h₂ _).trans_eq ?_)
  ring

theorem mark_scale (hc : 0 ≤ c) (hb : b ≤ c • w) (hψ : ψ ≤ c • φ) (hF : Measurable F)
    (hq : 0 ≤ q) : act (arm g b ψ b) F q ≤ ENNReal.ofReal c^3 * act (arm g w φ w) F q := by
  have hS (χ : I → ℝ) : Measurable fun r => spent χ q r * F r := (measurable_spent χ q).mul hF
  rw [arm_lag g b ψ b hF,arm_lag g w φ w hF]
  refine (chain_scale hc hb hb (hS ψ) hq).trans ?_
  have hs (r : I → ℝ) : spent ψ q r ≤ ENNReal.ofReal c * spent φ q r := by
    rw [spent,spent,Marks.lag,Marks.lag,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (mul_le_mul_left (window_le hc hψ i) _).trans_eq (mul_assoc ..)
  have h : act (mix g w w) (fun r => spent ψ q r * F r) q ≤
      ENNReal.ofReal c * act (mix g w w) (fun r => spent φ q r * F r) q := by
    rw [← act_scale _ (hS φ)]
    exact Marks.below _ hq fun r _ _ => (mul_le_mul_left (hs r) _).trans_eq (mul_assoc ..)
  exact (mul_le_mul_right h _).trans_eq (by ring)

/-- Split the chains behind an operator into their full value and the deficit. -/
theorem split_gap (hk : Tame g k) (a ψ b : I → ℝ) (α m : ℕ) :
    nu g (act k (chains g a ψ b α m)) + nu g (act k (gap g a ψ b α m)) =
      nu g (chains g a ψ b α m) * nu g (act k (Z g)) := by
  have hZ := measurable_Z g
  have hh : act k (chains g a ψ b α m) 1 + act k (gap g a ψ b α m) 1 =
      chains g a ψ b α m 1 / Z g 1 * act k (Z g) 1 := by
    rw [← act_add _ (measurable_chains ..),← act_scale _ hZ]
    exact Marks.congr _ zero_le_one fun r hr hu => chains_gap g hr hu
  have ht : chains g a ψ b α m 1 / Z g 1 * act k (Z g) 1 ≠ ∞ := by
    obtain ⟨d,hd,hh⟩ := hk
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (chains_top _ _ _ _ _ _) (Z_pos g 1).ne')
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hd (Z_top g 1)) (hh 1 zero_le_one le_rfl))
  have h₁ : act k (chains g a ψ b α m) 1 ≠ ∞ := ne_top_of_le_ne_top ht ((le_add_right le_rfl).trans_eq hh)
  have h₂ : act k (gap g a ψ b α m) 1 ≠ ∞ := ne_top_of_le_ne_top ht ((le_add_left le_rfl).trans_eq hh)
  have hp := (Z_pos g 1).ne'
  rw [nu,nu,← ENNReal.toReal_add (ENNReal.div_ne_top h₁ hp) (ENNReal.div_ne_top h₂ hp),
    ← ENNReal.add_div,hh,mul_div_assoc,ENNReal.toReal_mul]
  rfl
end

variable {A : ι → Place P} {C : P → ℝ} {D : ℝ} {n : ℕ} {c : ℝ} {a ψ b : ∀ i, (A i).I → ℝ}

/-- Windows below fixed multiples of the base window and of finitely many mark windows. -/
structure Within (A : ι → Place P) (n : ℕ) (c : ℝ) (a ψ b : ∀ i, (A i).I → ℝ) : Prop where
  one : 1 ≤ c
  a_nonneg : ∀ i, 0 ≤ a i
  ψ_nonneg : ∀ i, 0 ≤ ψ i
  b_nonneg : ∀ i, 0 ≤ b i
  a_le : ∀ i, a i ≤ c • (A i).w
  ψ_le : ∀ i, ψ i ≤ c • (A i).marks n
  b_le : ∀ i, b i ≤ c • (A i).w

namespace Within

theorem real_limit {f : ι → ℝ≥0∞} (h : Tendsto f U (𝓝 0)) :
    Tendsto (fun i => (f i).toReal) U (𝓝 0) :=
  (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem gap_le (h : Within A n c a ψ b) (α m : ℕ) (i : ι) (r : (A i).I → ℝ) :
    gap (A i).graph (a i) (ψ i) (b i) α m r ≤ ENNReal.ofReal c^(2*α+3*m) *
      gap (A i).graph (A i).w ((A i).marks n) (A i).w α m r :=
  gap_scale _ (zero_le_one.trans h.one) (h.a_le i) (h.ψ_le i) (h.b_le i) r

theorem chain_error (h : Within A n c a ψ b) (hA : Regular A C D U) (α m : ℕ) :
    Tendsto (fun i => nu (A i).graph (act (mix (A i).graph (b i) (a i))
      (gap (A i).graph (a i) (ψ i) (b i) α m))) U (𝓝 0) := by
  have hc := zero_le_one.trans h.one
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c^2 * ENNReal.ofReal c^(2*α+3*m))
    (hA.fade n α m 0) (.inr (by finiteness))
  rw [mul_zero] at hz
  refine real_limit (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => zero_le) fun i => ?_)
  have hm := measurable_gap (A i).graph (A i).w ((A i).marks n) (A i).w α m
  have h₁ := (chain_scale (g := (A i).graph) hc (h.b_le i) (h.a_le i)
    (measurable_gap (A i).graph (a i) (ψ i) (b i) α m) zero_le_one).trans
      (mul_le_mul_right ((Marks.below _ zero_le_one fun r _ _ => h.gap_le α m i r).trans_eq
        (act_scale _ hm _ _)) _)
  refine (ENNReal.div_le_div_right h₁ _).trans_eq ?_
  simp only [pow_zero,one_mul,after,iterate]
  rw [← mul_assoc,mul_div_assoc]
  rfl

theorem mark_error (h : Within A n c a ψ b) (hA : Regular A C D U) (α m : ℕ) :
    Tendsto (fun i => nu (A i).graph (act (arm (A i).graph (b i) (ψ i) (b i))
      (gap (A i).graph (a i) (ψ i) (b i) α m))) U (𝓝 0) := by
  have hc := zero_le_one.trans h.one
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c^3 * ENNReal.ofReal c^(2*α+3*m))
    (hA.fade n α m 1) (.inr (by finiteness))
  rw [mul_zero] at hz
  refine real_limit (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => zero_le) fun i => ?_)
  have hm := measurable_gap (A i).graph (A i).w ((A i).marks n) (A i).w α m
  have h₁ := (mark_scale (g := (A i).graph) hc (h.b_le i) (h.ψ_le i)
    (measurable_gap (A i).graph (a i) (ψ i) (b i) α m) zero_le_one).trans
      (mul_le_mul_right ((Marks.below _ zero_le_one fun r _ _ => h.gap_le α m i r).trans_eq
        (act_scale _ hm _ _)) _)
  have h₂ : act (arm (A i).graph (A i).w ((A i).marks n) (A i).w)
      (gap (A i).graph (A i).w ((A i).marks n) (A i).w α m) 1 ≤
        act (mix (A i).graph (A i).w (A i).w) (fun r => Z (A i).graph r *
          (spent ((A i).full n).V 1 r^1 * (A i).dip n α m r)) 1 := by
    rw [arm_lag _ _ _ _ hm]
    refine Marks.below _ zero_le_one fun r _ _ => ?_
    rw [pow_one,gap,mul_left_comm]
    exact mul_le_mul_right (mul_le_mul_left ((A i).spent_le ((A i).marks_le n) 1 r) _) _
  refine (ENNReal.div_le_div_right (h₁.trans (mul_le_mul_right (mul_le_mul_right h₂ _) _)) _).trans_eq ?_
  simp only [after,iterate]
  rw [← mul_assoc,mul_div_assoc]
  rfl

/-- In the limit all chains are independent. -/
theorem chains_limit (h : Within A n c a ψ b) (hA : Regular A C D U) {v μ : ℝ}
    (hv : Tendsto (fun i => nu (A i).graph (act (mix (A i).graph (b i) (a i)) (Z (A i).graph)))
      U (𝓝 v))
    (hμ : Tendsto (fun i => nu (A i).graph (act (arm (A i).graph (b i) (ψ i) (b i)) (Z (A i).graph)))
      U (𝓝 μ)) (α m : ℕ) :
    Tendsto (fun i => nu (A i).graph (chains (A i).graph (a i) (ψ i) (b i) α m))
      U (𝓝 (v^α * μ^m)) := by
  induction α with
  | zero =>
    induction m with
    | zero =>
      refine tendsto_const_nhds.congr fun i => ?_
      change _ = (Z (A i).graph 1 / Z (A i).graph 1).toReal
      rw [ENNReal.div_self (Z_pos _ 1).ne' (Z_top _ 1),ENNReal.toReal_one,pow_zero,pow_zero,mul_one]
    | succ m ih =>
      have hh := (ih.mul hμ).sub (h.mark_error hA 0 m)
      rw [sub_zero,mul_assoc,← pow_succ] at hh
      refine hh.congr fun i => ?_
      rw [← split_gap (tame_arm (A i).graph (h.b_nonneg i) (h.b_nonneg i)),chains_right,
        add_sub_cancel_right]
  | succ α ih =>
    have hh := (ih.mul hv).sub (h.chain_error hA α m)
    rw [sub_zero,mul_right_comm,← pow_succ] at hh
    refine hh.congr fun i => ?_
    rw [← split_gap (tame_mix (A i).graph (h.b_nonneg i) (h.a_nonneg i)),chains_left,
      add_sub_cancel_right]

end Within

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
