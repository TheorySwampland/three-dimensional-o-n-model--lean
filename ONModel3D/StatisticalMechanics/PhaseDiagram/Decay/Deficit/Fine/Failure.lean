module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Sieve

/-! An upper bound for the number of tuples with a prescribed set of failed
difference tests. The witness for each failure is chosen just once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L M K : ℝ} {d : ι → ℕ}
  {z o : ι → Site} {D : Finset ι} {X : Finset (ι → Site)} {n : ℕ}

theorem failure_volume (hM : 1 ≤ M) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hf : ∀ x ∈ X, ∀ i ∈ D, ¬Clear x z (margin M L (d i)) i) :
    (#X:ℝ) ≤ (72 * (Fintype.card ι:ℝ) * ((3*K*L)^3 * M^10))^Fintype.card ι *
      rate D L d (1/800) := by
  classical
  let P (t : ι → Line ι) (x : ι → Site) :=
    ∀ i ∈ D, (t i).1 ≠ i ∧ |((t i).coord x z i:ℝ)| ≤ margin M L (d i)
  have ha (x : ι → Site) (hx' : x ∈ X) : ∃ t ∈ univ, P t x := by
    have h (i : ι) : ∃ l : Line ι, i ∈ D →
        l.1 ≠ i ∧ |(l.coord x z i:ℝ)| ≤ margin M L (d i) := by
      by_cases hi : i ∈ D
      · obtain ⟨l,hl⟩ := Line.of_failure (hf x hx' i hi)
        exact ⟨l,fun _ => hl⟩
      exact ⟨(i,0,0,true,true,true),fun h => absurd h hi⟩
    choose t ht using h
    exact ⟨t,mem_univ _,ht⟩
  have hb (t) (_ : t ∈ univ) : ∑ _x ∈ X with P t _x, (1:ℝ) ≤
      ((3*K*L)^3 * M^10)^Fintype.card ι * rate D L d (1/800) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact line_volume (t := t) (z := z) hM hK hL hd
      (fun x h => hx x (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have h := cover (f := fun _ => 1) (fun _ _ => zero_le_one) ha hb
  rw [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fun,Line.card] at h
  rw [mul_pow, mul_assoc]
  push_cast at h
  exact h

theorem failure_count (hn : 72 ≤ (n:ℝ)) (hr : Fintype.card ι ≤ n)
    (hK : 1 ≤ K) (hK' : K ≤ n) (hL : 1 ≤ L)
    (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hf : ∀ x ∈ X, ∀ i ∈ D, ¬Clear x z (margin ((n:ℝ)^20) L (d i)) i) :
    (#X:ℝ) ≤ (n:ℝ)^(208*Fintype.card ι) * L^(3*Fintype.card ι) * rate D L d (1/800) := by
  have hn' : 1 ≤ (n:ℝ) := by linarith
  refine (failure_volume (one_le_pow₀ hn') hK hL hd hx hf).trans ?_
  rw [pow_mul (n:ℝ),pow_mul L,← mul_pow]
  have hr' : (Fintype.card ι:ℝ) ≤ n := by exact_mod_cast hr
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _)
    (rate_nonneg (by linarith))
  calc _ ≤ (n:ℝ) * n * (((n:ℝ)*n*L)^3 * ((n:ℝ)^20)^10) := by gcongr; linarith
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
