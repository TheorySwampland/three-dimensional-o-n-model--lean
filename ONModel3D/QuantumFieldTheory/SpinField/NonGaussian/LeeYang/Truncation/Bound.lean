module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Coefficient

/-! The finite truncation inequalities are stable under coefficientwise limits, so the same zero fourth cumulant cuts off every coefficient above the inserted degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

def Bounded (k : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, k ≤ n → ∀ R : ℝ, 1 ≤ R → 2 * 14^k ≤ R → powerSum a 3 < R⁻¹^4 →
    R * |jet a b (n+1)| ≤ (4 * 14^k + 2^k) * size a b (n+1)

theorem Bounded.of_control (h : Control p q k) (hk : 0 < k) (h0 : p.eval 0 = 1)
    (hs : p.Splits) : Bounded k p.coeff q.coeff :=
  fun _ hn _ hr hr' hR => h.high hk hn hr hr' h0 hs hR

theorem pass {ι : Type*} {f : Filter ι} [f.NeBot] {a b : ℕ → ℝ} {x y : ι → ℕ → ℝ}
    (ha : Tendsto x f (𝓝 a)) (hb : Tendsto y f (𝓝 b))
    (he : ∀ᶠ j in f, Bounded k (x j) (y j)) : Bounded k a b := by
  intro n hn R hr hr' hR
  have ht := ha.prodMk_nhds hb
  refine le_of_tendsto_of_tendsto
    ((((jet_cont (n+1)).tendsto (a,b)).comp ht).abs.const_mul R)
    ((((size_cont (n+1)).tendsto (a,b)).comp ht).const_mul (4*14^k+2^k)) ?_
  filter_upwards [he,((continuous_powerSum 3).continuousAt.tendsto.comp ha).eventually
    (gt_mem_nhds hR)] with j hj hu
  exact hj n hn R hr hr' hu

theorem Bounded.vanish {a b : ℕ → ℝ} (h : Bounded k a b)
    (h0 : powerSum a 3 = 0) (hn : k < n) : jet a b n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra he
    have hp := abs_pos.mpr he
    have ht : ∀ᶠ r : ℝ in atTop, r * |jet a b (n+1)| ≤
        (4*14^k+2^k)*size a b (n+1) := by
      filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*14^k)] with r hr hh
      exact h n (by omega) r hr hh (by rw [h0]; exact pow_pos (inv_pos.mpr (one_pos.trans_le hr)) _)
    obtain ⟨r,h₁,h₂⟩ := (ht.and (eventually_gt_atTop
      ((4*14^k+2^k)*size a b (n+1) / |jet a b (n+1)|))).exists
    exact (not_lt_of_ge h₁) ((div_lt_iff₀ hp).mp h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
