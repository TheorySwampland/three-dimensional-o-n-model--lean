module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The signed moment uses a fixed order. The second, even order
may grow with the ratio. Both bounds are uniform in the actual
finite set of magnetic windows and in all Gaussian labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance

open Filter Finset Budget.Trial.Magnetic
open Signs.Tail

variable {c d e s N H : ℝ} {r q K : ℕ}

structure Bound (c d e s N H : ℝ) (r q K : ℕ) : Prop where
  even : Even q
  degree : 2 ≤ q
  diagonal : ∀ δ : ℝ, δ ≤ H*N^(-s) → (q:ℝ)*δ ≤ 1/1024
  off : ∀ δ : ℝ, δ ≤ H*N^(-s) → (q:ℝ)^2*δ ≤ (1/1024:ℝ)^2
  tail : ∀ L : Finset Tag, (L.card:ℝ) ≤ N^e → L.card * rate q ≤ 1/2
  price : ∀ L : Finset Tag, (L.card:ℝ) ≤ N^e → ∀ {v b : ℝ},
    0 < v → 1/v ≤ H*N^c → 0 ≤ b → b ≤ H*N^(-d) →
      Joint.allowance v b r L q ≤ 1/N^K

theorem Bound.small (h : Bound c d e s N H r q K)
    {L : Finset Tag} {m : Tag → ℝ} {B : Tag → Tag → ℝ}
    (hm : ∀ i ∈ L, 0 ≤ m i ∧ m i ≤ 1/16)
    (hb : ∀ i ∈ L, ∀ j ∈ L, 0 ≤ B i j)
    (hd : ∀ i ∈ L, B i i ≤ H*N^(-s))
    (ho : (∑ i ∈ L, ∑ j ∈ L.erase i, B i j ^ 2) ≤ H*N^(-s)) :
    Small L m B q :=
  criterion hm hb (fun i hi => h.diagonal _ (hd i hi)) (h.off _ ho)

theorem select (hd : 2*c < d) (hs : 0 < s) (e : ℝ) (K : ℕ) :
    ∃ r : ℕ, ∀ H : ℝ, 0 ≤ H → ∀ᶠ N : ℝ in atTop, ∃ q : ℕ, Bound c d e s N H r q K := by
  obtain ⟨r,hr⟩ := order hd K
  refine ⟨r,fun H hH => ?_⟩
  filter_upwards [moment hr H,clipping hs hH c e K,rate_power hs zero_le_one e,
    cutoff_small hs hH,eventually_ge_atTop 1] with N hm hc he hb hn
  have hN := zero_lt_one.trans_le hn
  have hq := (cutoff_bounds hs hn).1
  refine ⟨cutoff s N,⟨even ..,hq,?_,?_,?_,?_⟩⟩
  · intro δ hδ
    have h₁ : (1:ℝ) ≤ cutoff s N := by exact_mod_cast (show 1 ≤ cutoff s N by omega)
    have h₂ := pow_le_pow_right₀ h₁ (show 1 ≤ 2 by decide)
    rw [pow_one] at h₂
    refine (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (hb.trans (by norm_num))
  · exact fun _ h => (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hb
  · intro L hL
    rw [one_mul] at he
    exact (mul_le_mul_of_nonneg_right hL (rate_nonneg _)).trans he
  · intro L hL v b hv hv' h₀ h₁
    exact (add_le_add (hm hv hv' h₀ h₁) (hc L hL hv hv')).trans_eq (add_halves _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance
