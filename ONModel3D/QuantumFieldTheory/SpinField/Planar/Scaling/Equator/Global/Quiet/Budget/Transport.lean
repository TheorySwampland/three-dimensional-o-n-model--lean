module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Transport
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! The geometric loss yields an explicit rate at a fixed angle.
An accumulated finite chain costs at most the entire tail starting
at the first table of the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Transport

open Set MeasureTheory Filter
open scoped Topology

variable {M : ℕ → ℝ → ℝ} {T L t : ℕ → ℝ} {D q C γ : ℝ} {k : ℕ → ℕ}

private theorem tail_le (hD : 0 ≤ D) (hC : 0 < C) (hγ : 0 < γ)
    {j m : ℕ} (hjm : j ≤ m) :
    (∑ d ∈ Finset.Ico j m, D * lossRate C γ d) ≤
      D / (1-Real.exp (-γ)) * lossRate C γ j := by
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
  let f (d : ℕ) := D / (1-Real.exp (-γ)) * lossRate C γ d
  have hd (d : ℕ) : D * lossRate C γ d = (-f (d+1)) - (-f d) := by
    have he : lossRate C γ (d+1) = lossRate C γ d * Real.exp (-γ) := by
      rw [lossRate,lossRate,Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_assoc]
    unfold f
    calc
      _ = (D / (1-Real.exp (-γ)) * (1-Real.exp (-γ))) * lossRate C γ d := by
        rw [div_mul_cancel₀ _ hp.ne']
      _ = _ := by rw [he,neg_sub_neg,mul_assoc,sub_mul,one_mul,mul_sub,
        mul_comm (Real.exp (-γ))]
  have hn : 0 ≤ f m := mul_nonneg (div_nonneg hD hp.le)
    (mul_nonneg hC.le (Real.exp_pos _).le)
  simp only [hd]
  rw [Finset.sum_Ico_sub (fun d => -f d) hjm,neg_sub_neg]
  exact sub_le_self _ hn

theorem fixed (ht : Transport M T (fun i => D * lossRate C γ i) D)
    (hC : 0 < C) (hγ : 0 < γ)
    (hroom : Tendsto (fun j : ℕ => L j - D*j) atTop atTop)
    (hk : Tendsto k atTop atTop)
    (hlate : ∀ᶠ i in atTop, T (k i) + 2*L (k i) ≤ t i)
    (hw : Flat (M ∘ k) (L ∘ k) t q) (A : ℝ) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ u : ℝ, |u| ≤ A →
      |M j (t i+u) - q| ≤ (1 + D/(1-Real.exp (-γ))) * lossRate C γ j := by
  filter_upwards [ht.chain] with j hj
  have hj' : 0 < lossRate C γ j := mul_pos hC (Real.exp_pos _)
  filter_upwards [hk.eventually_ge_atTop j,hlate,(hroom.comp hk).eventually_ge_atTop A,
    hw _ hj'] with i hji hi hr hf u hu
  change A ≤ L (k i) - D * k i at hr
  change ∀ v, |v-t i| ≤ L (k i) → |M (k i) v - q| < lossRate C γ j at hf
  have hl := hr.trans (sub_le_self _ (mul_nonneg ht.nonneg (Nat.cast_nonneg _)))
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hs : T (k i) ≤ t i + u := by
    linarith only [hi,hl,(abs_nonneg u).trans hu,hu₁]
  obtain ⟨hlo,hhi⟩ := hj j (k i) le_rfl hji (t i+u) hs
  have hx := hf (t i + u) (by rw [add_sub_cancel_left]; exact hu.trans hl)
  have hd := mul_nonneg ht.nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr hji : (j:ℝ) ≤ k i))
  have hj0 := mul_nonneg ht.nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ))
  have hy := hf (t i+u+D*((k i:ℝ)-j)) (abs_le.mpr
    ⟨by linarith only [hu₁,hd,hl],by linarith only [hu₂,hr,hj0]⟩)
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
  have hn := mul_nonneg (div_nonneg ht.nonneg hp.le) hj'.le
  exact abs_le.mpr ⟨by linarith only [hlo,(abs_lt.mp hx).1,hn],
    by linarith only [hhi,(abs_lt.mp hy).2,tail_le ht.nonneg hC hγ hji]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Transport
end
