module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Reduce

/-! Sum the reduced series. With no prescribed leg only neutral sources remain, so every series is a real alternating series of independent chains behind its operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {a ψ b d : I → ℝ} {k : Kernel I} {c : ℝ≥0∞} {F : Reading I}

/-- The kernel of the empty path. -/
def idle : Kernel I := fun u => if u = [] then 1 else 0

omit [Fintype I] in
theorem act_idle (F : Reading I) : act (idle : Kernel I) F = F := by
  funext q
  rw [act,tsum_eq_single [] fun u hu => by rw [idle,ite_eq_right hu,zero_mul],idle,
    ite_eq_left rfl,one_mul]
  rfl

theorem capped_idle : Capped g (idle : Kernel I) 1 := by
  unfold Capped
  rw [act_idle]
  exact fun r _ _ => by rw [one_mul]

/-- The complex series of a word behind an operator. -/
def sum (a ψ b : I → ℝ) (h p : ℝ) (k : Kernel I) (P N : I → ℕ) : ℂ :=
  total h p (behind g a ψ b k P N)

/-- The alternating series of independent chains behind an operator. -/
def wave (a ψ b : I → ℝ) (h p : ℝ) (k : Kernel I) : ℝ :=
  ∑' s : ℕ × ℕ, (-1)^(s.1+s.2) * h^s.1 * p^(s.1+2*s.2) / (s.1.factorial * s.2.factorial) *
    nu g (act k (chains g a ψ b s.1 s.2))

theorem sum_zero (a ψ b : I → ℝ) (h p : ℝ) (k : Kernel I) :
    sum g a ψ b h p k 0 0 = wave g a ψ b h p k := by
  let e (s : ℕ × ℕ) : Count := (s.1,s.1+2*s.2,s.2)
  have he : Function.Injective e := fun s t hs => by
    simp only [e,Prod.mk.injEq] at hs
    exact Prod.ext hs.1 hs.2.2
  rw [sum,total,wave,Complex.ofReal_tsum,← he.tsum_eq]
  · refine tsum_congr fun s => ?_
    have hz : behind g a ψ b k 0 0 (e s) =
        ((s.1+2*s.2).factorial:ℝ) * nu g (act k (chains g a ψ b s.1 s.2)) := by
      refine nu_scale _ ?_
      rw [← act_scale k (measurable_chains ..)]
      exact Marks.congr k zero_le_one fun r hr _ => zeroth_eq g a ψ b s.1 s.2 _ rfl hr
    rw [hz]
    have h₀ : ((s.1+2*s.2).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hi : (-Complex.I)^(s.1+(s.1+2*s.2)) = (-1)^(s.1+s.2) := by
      rw [show s.1+(s.1+2*s.2) = 2*(s.1+s.2) by ring,pow_mul,neg_sq,Complex.I_sq]
    have hc : coef h p (e s) * ((s.1+2*s.2).factorial:ℂ) =
        (-1)^(s.1+s.2) * h^s.1 * p^(s.1+2*s.2) / (s.1.factorial * s.2.factorial) := by
      simp only [coef,e,mul_pow]
      rw [← hi]
      field_simp
      ring
    push_cast
    rw [← mul_assoc,hc]
  · intro t ht
    by_contra hn
    refine ht ?_
    have hz : behind g a ψ b k 0 0 t = 0 := by
      have h₀ : act k (word g a ψ b t.1 t.2.1 t.2.2 0 0) 1 = 0 := by
        rw [Marks.congr k (H := fun _ => 0) zero_le_one fun r _ _ =>
          word_zero g a ψ b t.1 t.2.1 t.2.2 0 0 fun hh => hn ⟨(t.1,t.2.2),by
            simp only [Pi.zero_apply,Finset.sum_const_zero,add_zero] at hh
            exact Prod.ext rfl (Prod.ext hh rfl)⟩,Marks.act_zero]
      rw [behind,nu,h₀,ENNReal.zero_div,ENNReal.toReal_zero]
    change coef h p t * (behind g a ψ b k 0 0 t : ℂ) = 0
    rw [hz,Complex.ofReal_zero,mul_zero]

variable {g} (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b)
include ha hψ hb

theorem sum_first (hk : Capped g k c) (hc : c ≠ ∞) (h p : ℝ) (x : I) :
    sum g a ψ b h p k 0 (Pi.single x 1) =
      -Complex.I * h * wave g a ψ b h p (cat k (mix g (spot x) a)) +
      2 * (-Complex.I * p * wave g a ψ b h p (cat k (arm g (spot x) ψ b))) := by
  obtain ⟨e,he,hE⟩ := capped_arm g (ψ := ψ) (spot_nonneg x) hb
  let u (t : Count) := (t.1:ℝ) * behind g a ψ b (cat k (mix g (spot x) a)) 0 0 (t.1-1,t.2)
  let v (t : Count) := (t.2.2:ℝ) * ((t.2.1:ℝ) *
    behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 0 (t.1,t.2.1-1,t.2.2-1))
  have hu (t) : 0 ≤ u t := mul_nonneg (Nat.cast_nonneg _) nu_nonneg
  have hv (t) : 0 ≤ v t := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) nu_nonneg)
  have hs (t) : behind g a ψ b k 0 (Pi.single x 1) t = u t + 2 * v t :=
    behind_first ha hψ hb hk hc x t
  have hf := behind_slow ha hψ hb hk hc 0 (Pi.single x 1)
  have fu : Fine h p u := (hf.of_le fun t => by
    rw [abs_of_nonneg (hu t),hs]; linarith only [hv t]).fine h p
  have fv : Fine h p fun t => 2 * v t := (hf.of_le fun t => by
    rw [abs_of_nonneg (by linarith only [hv t]),hs]; linarith only [hu t]).fine h p
  rw [sum,show behind g a ψ b k 0 (Pi.single x 1) = fun t => u t + 2 * v t from funext hs,
    total_add fu fv,total_mul,total_single h p (behind g a ψ b (cat k (mix g (spot x) a)) 0 0),
    total_double h p fun t => (t.2.1:ℝ) *
      behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 0 (t.1,t.2.1-1,t.2.2),
    total_negative h p (behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 0),
    ← sum,← sum,sum_zero,sum_zero]
  norm_num

theorem sum_second (hk : Capped g k c) (hc : c ≠ ∞) (h p : ℝ) (x : I) :
    sum g a ψ b h p k 0 (Pi.single x 1 + Pi.single x 1) =
      -Complex.I * h * sum g a ψ b h p (cat k (mix g (spot x) a)) 0 (Pi.single x 1) +
      2 * (-Complex.I * p * sum g a ψ b h p (cat k (arm g (spot x) ψ b)) 0 (Pi.single x 1)) +
      2 * wave g a ψ b h p (cat k (ring g x ψ)) := by
  let u (t : Count) := (t.1:ℝ) *
    behind g a ψ b (cat k (mix g (spot x) a)) 0 (Pi.single x 1) (t.1-1,t.2)
  let v (t : Count) := (t.2.2:ℝ) * ((t.2.1:ℝ) *
    behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 (Pi.single x 1) (t.1,t.2.1-1,t.2.2-1))
  let w (t : Count) := (t.2.2:ℝ) * behind g a ψ b (cat k (ring g x ψ)) 0 0 (t.1,t.2.1,t.2.2-1)
  have hu (t) : 0 ≤ u t := mul_nonneg (Nat.cast_nonneg _) nu_nonneg
  have hv (t) : 0 ≤ v t := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) nu_nonneg)
  have hw (t) : 0 ≤ w t := mul_nonneg (Nat.cast_nonneg _) nu_nonneg
  have hs (t) : behind g a ψ b k 0 (Pi.single x 1 + Pi.single x 1) t = u t + 2 * v t + 2 * w t :=
    behind_second ha hψ hb hk hc x t
  have hf := behind_slow ha hψ hb hk hc 0 (Pi.single x 1 + Pi.single x 1)
  have fu : Slow u := hf.of_le fun t => by
    rw [abs_of_nonneg (hu t),hs]; linarith only [hv t,hw t]
  have fv : Slow fun t => 2 * v t := hf.of_le fun t => by
    rw [abs_of_nonneg (by linarith only [hv t]),hs]; linarith only [hu t,hw t]
  have fuv : Slow fun t => u t + 2 * v t := hf.of_le fun t => by
    rw [abs_of_nonneg (by linarith only [hu t,hv t]),hs]; linarith only [hw t]
  have fw : Slow fun t => 2 * w t := hf.of_le fun t => by
    rw [abs_of_nonneg (by linarith only [hw t]),hs]; linarith only [hu t,hv t]
  rw [sum,show behind g a ψ b k 0 (Pi.single x 1 + Pi.single x 1) =
      fun t => u t + 2 * v t + 2 * w t from funext hs,
    total_add (fuv.fine h p) (fw.fine h p),total_add (fu.fine h p) (fv.fine h p),total_mul,total_mul,
    total_single h p (behind g a ψ b (cat k (mix g (spot x) a)) 0 (Pi.single x 1)),
    total_double h p fun t => (t.2.1:ℝ) *
      behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 (Pi.single x 1) (t.1,t.2.1-1,t.2.2),
    total_negative h p (behind g a ψ b (cat k (arm g (spot x) ψ b)) 0 (Pi.single x 1)),
    total_double h p (behind g a ψ b (cat k (ring g x ψ)) 0 0),
    ← sum,← sum,← sum,sum_zero]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
