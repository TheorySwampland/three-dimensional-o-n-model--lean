module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Selection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Fixed-length selection when every index is close to an earlier
record. Moving backwards to a record loses at most a fixed amount
per selected interval. The cost of omitting the first few intervals
and leaving both margins is independent of the total length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian Budget

variable {χ : ℕ → ℝ} {C α τ A : ℝ} {M k : ℕ}

private theorem greedy (hg : Growth χ C)
    (hr : ∀ n : ℕ, ∃ v : ℕ, IsRecord χ (1+α) v ∧ v ≤ n ∧ n ≤ v+M)
    (hk : 0 < k) (hpay : (M : ℝ) + C/2 + A ≤ (1/32-τ)*k)
    (k₀ J i g n : ℕ) (hin : i ≤ n) :
    ∃ L : List Budget.Segment, Admissible χ α k₀ k J n L ∧
      (∀ b ∈ L, b.long = true ∧ i+g ≤ b.u) ∧
      (χ n-χ i)/2 + A * L.length - totalCost χ 0 τ L ≤
        ((n : ℝ)-i)/32 + ((g : ℝ)+k+M+C/2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨v, hv, hvn, hgap⟩ := hr n
    by_cases h : i+g+k ≤ v
    · let u := v-k
      have hu : u+k = v := by unfold u; omega
      obtain ⟨L, hL, hs, hc⟩ := ih u (by omega) (by omega)
      refine ⟨⟨u,v,true⟩ :: L, (Budget.long_cons hL hu hv).mono hvn, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨rfl, by dsimp only; omega⟩
        exact hs _ hb
      have he : (u : ℝ) + k = v := by exact_mod_cast hu
      have ht : (v : ℝ)-u = k := by linarith only [he]
      have hl : (v : ℝ) ≤ n := Nat.cast_le.mpr hvn
      have hh : (n : ℝ) ≤ (v : ℝ) + M := by exact_mod_cast hgap
      rw [totalCost_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      simp only [Budget.Segment.cost, ↓reduceIte, ht]
      linarith only [hc, hg hvn, hpay, he, hl, hh]
    refine ⟨[], admissible_nil, by simp, ?_⟩
    have hn : (n : ℝ) ≤ (i : ℝ)+g+k+M := by
      exact_mod_cast (show n ≤ i+g+k+M by omega)
    simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, totalCost, List.map_nil,
      List.sum_nil, sub_zero]
    linarith only [hg hin, hn, (Nat.cast_le.mpr hin : (i : ℝ) ≤ n)]

/-- The long interval length is chosen before the margin, the
clearance, and the number of initial factors to be omitted. -/
theorem select (hg : Growth χ C)
    (hr : ∀ n : ℕ, ∃ v : ℕ, IsRecord χ (1+α) v ∧ v ≤ n ∧ n ≤ v+M)
    (hτ : 0 < τ) (ht : τ < 1/128) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ k₀ J I g : ℕ, ∃ D : ℝ, ∀ i j : ℕ, i+g ≤ j →
      ∃ L : List Budget.Segment, Admissible χ α k₀ k J (j-g) L ∧
        (∀ b ∈ L, b.long = true ∧ i+g ≤ b.u) ∧
        (χ j-χ i)/2 + A * L.length - totalCost χ 0 τ (L.drop I) ≤
          ((j : ℝ)-i)/32 + D := by
  have h₀ : 0 < 1/32 - τ := by linarith only [ht]
  have h₁ : Tendsto (fun k : ℕ => (1/32-τ)*(k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h₀
  filter_upwards [eventually_gt_atTop 0, h₁.eventually_ge_atTop ((M : ℝ)+C/2+A)] with k hk hpay
  intro k₀ J I g
  refine ⟨2*(g : ℝ)+k+M+C+I*((k : ℝ)+C/2), ?_⟩
  intro i j hij
  obtain ⟨L, hL, hs, hc⟩ := greedy hg hr hk hpay k₀ J i g (j-g) (by omega)
  refine ⟨L, hL, hs, ?_⟩
  have he := hg (Nat.sub_le j g)
  rw [Nat.cast_sub (by omega : g ≤ j)] at he hc
  linarith only [hc, he, Segment.drop_cost hg hτ.le hL I, Nat.cast_nonneg (α := ℝ) g]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
