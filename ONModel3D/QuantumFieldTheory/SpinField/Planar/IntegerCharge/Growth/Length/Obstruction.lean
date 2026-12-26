module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Contradiction

/-! Delete the exceptional terminal scales before testing the mass
sequence. Their total cost fits inside the linear surplus, while half
of the short-segment charge covers the fixed short fee. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian NonGaussian.Budget
open scoped Topology

theorem obstruction {x : ℕ → ℝ} {C c θ : ℝ} (hg : Budget.Growth x C) (hc : 0 < c)
    (hc' : c ≤ 1) (hθ : 0 < θ) (D : ℝ) :
    ∀ᶠ k₀ : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (J : ℕ) (d : ℝ), 0 ≤ d → ∀ᶠ k : ℕ in atTop, 0 < k ∧
        ∀ (I V : ℕ) (E : ℝ) (a : ℕ → ℕ) (B : Set ℕ), Tendsto a atTop atTop → Rare a B →
          ∀ᶠ n in atTop, x (a n) ≤ (2-θ)*a n →
            ∃ L, Admissible x η k₀ k J (a n) L ∧ (∀ s ∈ L, s.v ∉ B) ∧
              ∀ M, MassBounds x c τ I V L M →
                x (a n) - a n + d * longCount L + D / (k₀:ℝ)^2 * shortCount L + E <
                  -Real.logb 2 (M L.length / M 0) := by
  have hhalf := half_pos hc
  have hhalf' : c/2 ≤ 1 := by linarith only [hc']
  filter_upwards [eventually_gt_atTop 0, eventually_short_fee hc D] with k₀ h₀ hfee
  obtain ⟨ε,hε,hm⟩ := net hg hhalf hhalf' hθ h₀
  filter_upwards [hm] with η hη
  filter_upwards [hη, self_mem_nhdsWithin] with τ hτ hpos
  have ht : 0 < τ := hpos
  intro J d hd
  filter_upwards [hτ J d] with k hk
  refine ⟨hk.1, ?_⟩
  intro I V E a B ha hb
  let F := ((I : ℝ) + V) * ((k : ℝ) + C/2 + c)
  have hC := hg.nonneg
  have hcost : 0 < (k : ℝ) + C/2 + c/2 := by positivity
  filter_upwards [ha.eventually (hk.2 (E + F)), hb _ (div_pos hε hcost)] with n hn hrare hx
  obtain ⟨L,hL,hlow⟩ := hn hx
  obtain ⟨S,hS,hgood,hlong,htrim⟩ := trim hL hg hhalf.le ht.le h₀ hk.1 B
  refine ⟨S,hS,hgood,fun M hM => ?_⟩
  rw [div_mul_eq_mul_div] at hrare
  have hbad := (le_div_iff₀ hcost).mp hrare
  have hcount := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlong) hd
  have hu := hM.total hg hS h₀ hk.1 hc.le ht.le
  have he := hS.cost_add_short (c/2) (c/2) τ
  rw [add_halves] at he
  have hf := mul_le_mul_of_nonneg_right hfee.le (Nat.cast_nonneg (α := ℝ) (shortCount S))
  unfold F at hlow
  linarith only [hlow,htrim,hbad,hcount,hu,he,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
