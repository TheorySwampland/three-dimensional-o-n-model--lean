module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average.Definition

/-! The exclusion test for each distance may require a different
minimum margin. One sequence of rows tests them all. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Filter NonGaussian.Budget
open Return (block_grows middle_shift)

def margin (L : ℕ → ℕ) (N n i j : ℕ) : Prop :=
  n ≤ i + N ∧ i + 10 ≤ j ∧ L (j-i) ≤ i ∧ j + L (j-i) ≤ n

def budget (s : ℕ) : ℕ := 4*8^s + 2*s + 2

def sample (b : ℕ → Band) (s : ℕ) := dyadicLog (X (b s))

variable {D α ρ C : ℝ} {n : ℕ → ℕ} {b : ℕ → Band} {L : ℕ → ℕ}

theorem pairs (hn : ∀ s, budget s ≤ n s)
    (hm : ∀ s, (2:ℝ)^(n s) * m (b s) ≤ D)
    (hp : ∀ s i j, margin L (budget s) (n s) i j →
      IsRecord (sample b s) (1+α) i → IsRecord (sample b s) (1+α) j →
      Wide α ρ C (b s) i j) :
    WidePairs (schedule hn hm) (roots n (sample b) (1+α)) α ρ C := by
  intro d hd
  filter_upwards [block_grows.eventually_ge_atTop d, block_grows.eventually_ge_atTop (L d),
    middle_shift d, eventually_ge_atTop d] with k hkd hd' hs hk h h'
  obtain ⟨he,hrec⟩ := h
  have hi := h'.2
  have hu := (at_middle hn he hkd).1
  have hl := middle_bounds he
  let s := Nat.log 8 k
  let v := start (n s) s
  have hv : n s = v + budget s := (Nat.sub_add_cancel (hn s)).symm
  change IsRecord (sample b (Nat.log 8 (k-d))) (1+α)
    (start (n (Nat.log 8 (k-d))) (Nat.log 8 (k-d)) + (k-d)) at hi
  rw [(hs he).2] at hi
  change Wide α ρ C (b s) (radius n k - 2 - d) (radius n k - 2)
  rw [hu, Nat.add_sub_cancel]
  change Wide _ _ _ _ (v+k-d) (v+k)
  have hj : v + k - d = v + (k - d) := by omega
  rw [hj]
  refine hp s _ _ ?_ hi hrec
  have hb : s < 8^s := Nat.lt_pow_self (by decide)
  change 2*8^s ≤ k ∧ k < 4*8^s at hl
  change L d ≤ s at hd'
  change d ≤ s at hkd
  unfold margin
  rw [show v+k-(v+(k-d)) = d by omega]
  unfold budget at hv ⊢
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
