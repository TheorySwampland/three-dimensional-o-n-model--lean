module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Rate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Make the clipping cost small by fixing a sufficiently high moment.
Only the first input can have a fixed, nonvanishing moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Real
open Selection.Meet (PositiveScale depth)

def entry (y : ℝ) (i : ℕ) : ℝ := if i = 0 then y⁻¹ else y^((3:ℝ)/2)

theorem entry_pos {y : ℝ} (hy : 0 < y) (i : ℕ) : 0 < entry y i := by
  unfold entry
  split <;> positivity

def size (d y : ℝ) (i : ℕ) : ℝ := if i = 0 then d else y^((15:ℝ)/8)

theorem size_pos {d y : ℝ} (hd : 0 < d) (hy : 0 < y) (i : ℕ) : 0 < size d y i := by
  unfold size
  split <;> positivity

private theorem ratio {σ : Type*} {F : Filter σ} {y : σ → ℝ}
    (hy : PositiveScale F y) (d : ℝ) :
    ∀ᶠ s in F, ∀ i, 2*size d (y s) i / entry (y s) i ≤ y s^((1:ℝ)/4) := by
  filter_upwards [hy.pos,absorb hy (u := 1/4) (v := 1) (by norm_num) (2*d),
    absorb hy (u := 1/4) (v := 3/8) (by norm_num) 2] with s hs h h'
  intro i
  unfold size entry
  split
  · rw [Real.rpow_one] at h
    rwa [div_inv_eq_mul]
  · rwa [mul_div_assoc,← Real.rpow_sub hs,show (15:ℝ)/8-3/2 = 3/8 by norm_num]

private theorem clip {u ρ y S a e : ℝ} (hu : 0 ≤ u) (hρ : 0 < ρ)
    (hy : 0 < y) (hy' : y ≤ 1) (hS : 0 ≤ S) (ha : 0 < a) (he : 0 < e)
    (b n : ℕ) (hp : S*(u^3/ρ)^n ≤ y^(-(b:ℝ))) (hr : 2*a/e ≤ y^((1:ℝ)/4)) :
    u^(3*n)*(S*(a*(2*a/e)^(4*b))) ≤ e*ρ^n := by
  have h₀ : 2*a/e ≤ 1 := hr.trans (Real.rpow_le_one hy.le hy' (by norm_num))
  have hae : a ≤ e := by linarith only [ha,(div_le_one he).mp h₀]
  have hpow : (2*a/e)^(4*b) ≤ y^b := by
    refine (pow_le_pow_left₀ (by positivity) hr (4*b)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hy.le]
    push_cast
    rw [show (1:ℝ)/4*(4*b) = b by ring,Real.rpow_natCast]
  rw [Real.rpow_neg hy.le,Real.rpow_natCast,← one_div,
    le_div_iff₀ (by positivity),div_pow,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),one_mul] at hp
  calc
    _ ≤ u^(3*n)*(S*(e*y^b)) := by gcongr
    _ = e*(S*(u^3)^n*y^b) := by rw [pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp he.le

theorem clipping (D : ℕ) {u ρ : ℝ} (hu : 1 ≤ u) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ N : ℕ, ∀ {σ : Type*} {F : Filter σ} {y : σ → ℝ}, PositiveScale F y →
    ∀ d > (0:ℝ), ∀ S ≥ (0:ℝ), ∀ᶠ s in F, ∀ i,
      u^(3*((3*depth y D s+1)+1))*(S*(size d (y s) i*
        (2*size d (y s) i/entry (y s) i)^N)) ≤ entry (y s) i*ρ^((3*depth y D s+1)+1) := by
  obtain ⟨b,hb⟩ := power_price D (u^3/ρ) ((one_le_div hρ.1).mpr
    (hρ.2.le.trans (one_le_pow₀ hu)))
  refine ⟨4*b,?_⟩
  intro σ F y hy d hd S hS
  filter_upwards [hy.pos,hy.zero.eventually_le_const zero_lt_one,
    hb hy S hS,ratio hy d] with s hs hs' h hr
  intro i
  exact clip (zero_le_one.trans hu) hρ.1 hs hs' hS (size_pos hd hs i) (entry_pos hs i)
    b _ h (hr i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
