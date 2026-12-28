module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pressure comparison at all levels of a finite trial. The volume
growth is paid for by two source factors. The resulting exponent must
dominate the decay exponent of the tuned comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Finset Filter Real
open scoped Topology

/-- The volume scale is `λ³` and the per-cell linear source scale is
`λ^(-d)`. The residual exponent may be any positive number below
`2*d - 3`. -/
theorem source_exponent {b d σ : ℝ} (hb : 1 < b) (hs : 0 < σ) (hd : σ < 2*d - 3) :
    b ^ 3 * (b ^ (-d)) ^ 2 < b ^ (-σ) ∧ b ^ (-σ) < 1 := by
  have hb' : 0 < b := zero_lt_one.trans hb
  refine ⟨?_, rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hs)⟩
  rw [← rpow_mul_natCast hb'.le, ← rpow_natCast b 3, ← rpow_add hb']
  apply rpow_lt_rpow_of_exponent_lt hb
  push_cast
  linarith

/-- Multiplicative partition identities for the weighted, zero-source
and target tables. The three real scalar corrections are compared
within each layer, before summation. -/
def Layers (m : ℕ) (C δ ρ Z W M : ℝ) : Prop :=
  ∃ V B Y : ℕ → ℝ,
    Z = ∏ j ∈ range (m+1), exp (V j) ∧
    W = ∏ j ∈ range (m+1), exp (B j) ∧
    M = ∏ j ∈ range (m+1), exp (Y j) ∧
    ∀ j ≤ m, |V j - B j - Y j| ≤ C * (ρ ^ j * δ ^ (m-j))

namespace Layers

variable {m : ℕ} {C δ ρ Z W M : ℝ}

/-- The two geometric costs are summed with their actual exponents.
There is no factor growing with the number of layers. -/
theorem sum_bound {e : ℕ → ℝ} (hC : 0 ≤ C) (hd : 0 ≤ δ) (hr : δ < ρ)
    (h : ∀ j ≤ m, |e j| ≤ C * (ρ ^ j * δ ^ (m-j))) :
    |∑ j ∈ range (m+1), e j| ≤ C * (ρ ^ (m+1) / (ρ - δ)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ range (m+1), |e j|
      _ ≤ ∑ j ∈ range (m+1), C * (ρ ^ j * δ ^ (m+1-1-j)) :=
        sum_le_sum fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))
      _ = C * ((ρ ^ (m+1) - δ ^ (m+1)) / (ρ - δ)) := by
        rw [← mul_sum, geom₂_sum hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hd _))
          (sub_pos.mpr hr).le) hC

theorem ratio (h : Layers m C δ ρ Z W M) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hr : δ < ρ) :
    0 < M ∧ ∃ e, |e| ≤ C * (ρ ^ (m+1) / (ρ - δ)) ∧ Z / W = M * exp e := by
  obtain ⟨V, B, Y, rfl, rfl, rfl, he⟩ := h
  refine ⟨prod_pos fun _ _ => exp_pos _, ∑ j ∈ range (m+1), (V j - B j - Y j),
    sum_bound hC hd hr he, ?_⟩
  rw [← exp_sum, ← exp_sum, ← exp_sum, sum_sub_distrib, sum_sub_distrib, ← exp_sub,
    ← exp_add, add_sub_cancel]

theorem bounds (h : Layers m C δ ρ Z W M) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hr : δ < ρ) :
    M * exp (-(C * (ρ ^ (m+1) / (ρ - δ)))) ≤ Z / W ∧
    Z / W ≤ M * exp (C * (ρ ^ (m+1) / (ρ - δ))) := by
  obtain ⟨hm, e, hb, he⟩ := h.ratio hC hd hr
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp hb).1) hm.le,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp hb).2) hm.le⟩

theorem limit {Z W : ℕ → ℝ} (hC : 0 ≤ C) (hd : 0 ≤ δ) (hr : δ < ρ) (hr' : ρ < 1)
    (h : ∀ᶠ n in atTop, Layers n C δ ρ (Z n) (W n) M) :
    Tendsto (fun n => Z n / W n) atTop (𝓝 M) := by
  have ht : Tendsto (fun n : ℕ => C * (ρ ^ (n+1) / (ρ - δ))) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (hd.trans hr.le) hr').comp
      (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, zero_div, mul_zero] using (ht.div_const (ρ-δ)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (h.mono fun _ hn => (hn.bounds hC hd hr).1)
    (h.mono fun _ hn => (hn.bounds hC hd hr).2)
  · simpa using ht.neg.rexp.const_mul M
  · simpa using ht.rexp.const_mul M

end Layers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
