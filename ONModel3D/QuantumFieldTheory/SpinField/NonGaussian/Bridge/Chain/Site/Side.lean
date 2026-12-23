module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Compare

/-! The series with one additional positive leg window. This window either closes a negative leg of the source or closes at the site itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {a ψ b d : I → ℝ} {k : Kernel I} {c : ℝ≥0∞} {F : Reading I}

omit [Fintype I] in
theorem legsAt_one (x : I) : legsAt x 1 = Pi.single x 1 := by rw [legsAt,legsAt,zero_add]

omit [Fintype I] in
theorem legsAt_two (x : I) : legsAt x 2 = Pi.single x 1 + Pi.single x 1 := by rw [legsAt,legsAt_one]

/-- Counting the negative leg which has been removed keeps a geometric bound. -/
theorem Slow.negative {f : Count → ℝ} (hf : Slow f) :
    Slow fun t => (t.2.1:ℝ) * f (t.1,t.2.1-1,t.2.2) := by
  obtain ⟨C,A,B,D,hA,hB,hD,hh⟩ := hf
  refine ⟨C,A,2*(B+1),D,hA,by positivity,hD,fun t => ?_⟩
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hh (0,0,0)); simpa [rate] using this
  have hn : (t.2.1:ℝ) * B^(t.2.1-1) ≤ (2*(B+1))^t.2.1 := by
    rcases t.2.1 with _ | n
    · simp
    rw [Nat.add_sub_cancel,mul_pow]
    refine mul_le_mul (by exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le)
      ((pow_le_pow_left₀ hB (le_add_of_nonneg_right zero_le_one) n).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left hB) n.le_succ)) (by positivity) (by positivity)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hh _) (Nat.cast_nonneg _)).trans ?_
  simp only [rate]
  calc
    _ = C * (A^t.1 * D^t.2.2) * ((t.2.1:ℝ) * B^(t.2.1-1)) := by ring
    _ ≤ C * (A^t.1 * D^t.2.2) * (2*(B+1))^t.2.1 :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

variable (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (hd : 0 ≤ d)
include ha hψ hb hd

private theorem side_value (t : Count) (N : I → ℕ) :
    ∑ i, d i * nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1) N) =
      ((∑ i, ENNReal.ofReal (d i) * word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1) N 1) /
        Z g 1).toReal := by
  have hz (i : I) := (word_below g ha hψ hb t (Pi.single i 1) N).top ENNReal.ofReal_ne_top
  rw [ENNReal.sum_div,ENNReal.toReal_sum fun i _ => by
    rw [mul_div_assoc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hz i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_div_assoc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hd i),nu]

theorem side_first (h p : ℝ) (x : I) :
    (total h p fun t => ∑ i, d i *
        nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1) (Pi.single x 1))) =
      -Complex.I * p * sum g a ψ b h p (mix g d b) 0 (Pi.single x 1) +
        wave g a ψ b h p (mix g d (spot x)) := by
  have k₁ := capped_mix (g := g) hd hb
  have k₂ := capped_mix (g := g) hd (spot_nonneg x)
  let u (t : Count) := (t.2.1:ℝ) * behind g a ψ b (mix g d b) 0 (Pi.single x 1) (t.1,t.2.1-1,t.2.2)
  have hs (t : Count) : ∑ i, d i *
      nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1) (Pi.single x 1)) =
        u t + behind g a ψ b (mix g d (spot x)) 0 0 t := by
    have t₁ := act_top ha hψ hb k₁ ENNReal.ofReal_ne_top (t.1,t.2.1-1,t.2.2) 0 (Pi.single x 1)
    have t₂ := act_top ha hψ hb k₂ ENNReal.ofReal_ne_top t 0 0
    rw [side_value g ha hψ hb hd,extra_first g a ψ b d _ _ _ x zero_le_one,ENNReal.add_div,
      mul_div_assoc,ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) t₁) t₂,
      ENNReal.toReal_mul,ENNReal.toReal_natCast]
    rfl
  have fu : Slow u := (behind_slow ha hψ hb k₁ ENNReal.ofReal_ne_top 0 (Pi.single x 1)).negative
  have fv := behind_slow ha hψ hb k₂ ENNReal.ofReal_ne_top 0 0
  simp only [hs]
  rw [total_add (fu.fine h p) (fv.fine h p),
    total_negative h p (behind g a ψ b (mix g d b) 0 (Pi.single x 1)),← sum,← sum,sum_zero]

theorem side_second (h p : ℝ) (x : I) :
    (total h p fun t => ∑ i, d i * nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1)
        (Pi.single x 1 + Pi.single x 1))) =
      -Complex.I * p * sum g a ψ b h p (mix g d b) 0 (Pi.single x 1 + Pi.single x 1) +
        2 * sum g a ψ b h p (mix g d (spot x)) 0 (Pi.single x 1) := by
  have k₁ := capped_mix (g := g) hd hb
  have k₂ := capped_mix (g := g) hd (spot_nonneg x)
  let u (t : Count) := (t.2.1:ℝ) *
    behind g a ψ b (mix g d b) 0 (Pi.single x 1 + Pi.single x 1) (t.1,t.2.1-1,t.2.2)
  have hs (t : Count) : ∑ i, d i * nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1)
      (Pi.single x 1 + Pi.single x 1)) =
        u t + 2 * behind g a ψ b (mix g d (spot x)) 0 (Pi.single x 1) t := by
    have t₁ := act_top ha hψ hb k₁ ENNReal.ofReal_ne_top (t.1,t.2.1-1,t.2.2) 0
      (Pi.single x 1 + Pi.single x 1)
    have t₂ := act_top ha hψ hb k₂ ENNReal.ofReal_ne_top t 0 (Pi.single x 1)
    rw [side_value g ha hψ hb hd,extra_second g a ψ b d _ _ _ x zero_le_one,ENNReal.add_div,
      mul_div_assoc,mul_div_assoc,ENNReal.toReal_add
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) t₁) (ENNReal.mul_ne_top (by norm_num) t₂),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    rfl
  have fu : Slow u := (behind_slow ha hψ hb k₁ ENNReal.ofReal_ne_top 0
    (Pi.single x 1 + Pi.single x 1)).negative
  have fv := (behind_slow ha hψ hb k₂ ENNReal.ofReal_ne_top 0 (Pi.single x 1)).fine h p
  have fv' : Fine h p fun t => 2 * behind g a ψ b (mix g d (spot x)) 0 (Pi.single x 1) t := by
    refine (fv.mul_left (2:ℂ)).congr fun t => ?_
    push_cast
    ring
  simp only [hs]
  rw [total_add (fu.fine h p) fv',total_mul,
    total_negative h p (behind g a ψ b (mix g d b) 0 (Pi.single x 1 + Pi.single x 1)),← sum,← sum]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
