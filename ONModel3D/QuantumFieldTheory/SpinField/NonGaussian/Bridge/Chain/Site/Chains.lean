module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Step

/-! A neutral source with no prescribed leg is a factorial multiple of independent operators: one ordinary chain for each single leg and one marked chain for each double leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {F : Reading I} (a ψ b d : I → ℝ) (α β m : ℕ) (x : I)

/-- α ordinary chains from b to a, then m chains from b to b marked in ψ. -/
def chains : Reading I := iterate (mix g b a) α (iterate (arm g b ψ b) m (Z g))

omit [DecidableEq I] in
theorem measurable_chain {k : Kernel I} [DecidableEq I] (hF : Measurable F) (n : ℕ) :
    Measurable (iterate k n F) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact measurable_act _ ih

theorem measurable_chains : Measurable (chains g a ψ b α m) :=
  measurable_chain (measurable_chain (measurable_Z g) m) α

theorem chains_left : act (mix g b a) (chains g a ψ b α m) = chains g a ψ b (α+1) m := rfl

theorem chains_right : act (arm g b ψ b) (chains g a ψ b α m) = chains g a ψ b α (m+1) :=
  Marks.iterate_swap _ _ _ (measurable_chain (measurable_Z g) m)

theorem zeroth_eq (n : ℕ) (h : α + 2*m = n) (hq : 0 ≤ q) :
    zeroth g a ψ b α n m q = (n.factorial : ℝ≥0∞) * chains g a ψ b α m q := by
  induction n using Nat.strong_induction_on generalizing α m q with
  | _ n ih =>
    rcases n with _ | n
    · obtain ⟨rfl,rfl⟩ : α = 0 ∧ m = 0 := by omega
      simp only [zeroth,word,tally,lab,dbl,add_zero,seen_zero,Nat.factorial_zero,Nat.cast_one,
        one_mul]
      rfl
    have h₁ : (α:ℝ≥0∞) * act (mix g b a) (zeroth g a ψ b (α-1) n m) q =
        α * (n.factorial * chains g a ψ b α m q) := by
      rcases α with _ | α
      · simp
      congr 1
      rw [← chains_left,← act_scale _ (measurable_chains ..)]
      exact Marks.congr _ hq fun r hr _ => ih n (Nat.lt_succ_self n) α m (by omega) hr
    have h₂ : 2 * (m:ℝ≥0∞) * n * act (arm g b ψ b) (zeroth g a ψ b α (n-1) (m-1)) q =
        2 * m * (n.factorial * chains g a ψ b α m q) := by
      rcases m with _ | m
      · simp
      obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
      rw [mul_assoc _ (((k+1:ℕ)):ℝ≥0∞)]
      congr 1
      rw [← chains_right,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
      congr 1
      rw [← act_scale _ (measurable_chains ..)]
      exact Marks.congr _ hq fun r hr _ => ih k (by omega) α m (by omega) hr
    rw [zeroth_succ g a ψ b α n m hq,h₁,h₂,← add_mul,← mul_assoc,Nat.factorial_succ,Nat.cast_mul]
    congr 2
    exact_mod_cast h

/-- A source whose total charge is not zero has no reading. -/
theorem tally_zero {A D : I → ℝ≥0∞} {F : (I → ℕ) → ℝ≥0∞}
    (h : ∀ p, ∑ i, p i = α + 2*m → F p = 0) : tally A D α m F = 0 := by
  have hd (m : ℕ) {G : (I → ℕ) → ℝ≥0∞} (h : ∀ p, ∑ i, p i = 2*m → G p = 0) : dbl D m G = 0 := by
    induction m generalizing G with
    | zero => exact h 0 (by simp)
    | succ m ih =>
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ih fun p hp => h _ (by
        simp only [Pi.add_apply,Finset.sum_add_distrib,hp,Occupation.double,Occupation.unit,
          Finset.sum_pi_single']
        simp; ring),mul_zero]
  have hl (α : ℕ) {G : (I → ℕ) → ℝ≥0∞} (h : ∀ p, ∑ i, p i = α → G p = 0) : lab A α G = 0 := by
    induction α generalizing G with
    | zero => exact h 0 (by simp)
    | succ α ih =>
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ih fun p hp => h _ (by simp [Finset.sum_add_distrib,hp]),mul_zero]
  exact hl α fun u hu => hd m fun v hv => h _ (by
    simp only [Pi.add_apply,Finset.sum_add_distrib,hu,hv])

theorem word_zero (p n : I → ℕ) (h : α + 2*m + ∑ i, p i ≠ β + ∑ i, n i) :
    word g a ψ b α β m p n q = 0 := by
  refine tally_zero _ _ fun u hu => ?_
  have hl (β : ℕ) {A : I → ℝ≥0∞} {G : (I → ℕ) → ℝ≥0∞} (h : ∀ p, ∑ i, p i = β → G p = 0) :
      lab A β G = 0 := by
    induction β generalizing G with
    | zero => exact h 0 (by simp)
    | succ α ih =>
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ih fun p hp => h _ (by simp [Finset.sum_add_distrib,hp]),mul_zero]
  refine hl β fun v hv => ?_
  have hz := Occupation.unbalanced g (p := u+p) (n := v+n) (by
    simpa only [Pi.add_apply,Finset.sum_add_distrib,hu,hv] using h) q
  change Sector.tagged g q (u+p) (v+n) = 0 at hz
  rw [seen,lift,Sector.residual,hz,zero_div,ENNReal.ofReal_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
