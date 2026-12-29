module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! A summable cost for the entire aperture band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift

open Filter Real Set
open scoped Topology

/-- Only the fixed aperture and the selected length enter the threshold.
It can tend to infinity at an arbitrary rate. -/
theorem thresholds {Q : ℕ → ℝ → Prop} (h : ∀ᶠ k in atTop, ∀ᶠ t in atTop, Q k t) :
    ∃ T : ℕ → ℝ, Monotone T ∧ ∀ᶠ k in atTop, ∀ t ≥ T k, Q k t := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp h
  choose! s hs using fun k hk => eventually_atTop.mp (hn k hk)
  have hr (i : ℕ) : (Finset.range (i + 1)).Nonempty :=
    ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  let T (i : ℕ) := (Finset.range (i + 1)).sup' (hr i) s
  refine ⟨T, fun i j hij => Finset.sup'_mono s
    (Finset.range_mono (Nat.succ_le_succ hij)) (hr i), ?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi t ht
  exact hs i hi t ((Finset.le_sup' s (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans ht)

def cost (A B K D : ℝ) := A + π*(B*(1+K)+2*D)

variable {A B K D γ z x : ℝ} {k : ℕ}

theorem cost_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) (hd : 0 ≤ D) :
    0 ≤ cost A B K D := by
  unfold cost
  positivity

theorem cost_le (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hz : z ≤ 0) (hx : x ≤ Window.aperture z k) (γ : ℝ) :
    A * (exp x)^(1/8:ℝ) + π*(B*((exp x)^(3/200:ℝ)/span k)*(1+K) + 2*(D*span k^γ))
      ≤ Window.lossRate (cost A B K D) (exponent γ) k := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (sweep_power (γ := γ) hz hx) ha)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cut_power (γ := γ) hz hx) hb)
        (add_nonneg zero_le_one hk))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (arm_power γ k) hd) zero_le_two))
      pi_pos.le)) ?_
  unfold Window.lossRate cost
  exact le_of_eq (by ring)

theorem budget {P F X Z f w R : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hz : z ≤ 0) (hx : x ≤ Window.aperture z k)
    (hu : B * ((exp x)^(3/200:ℝ)/span k) ≤ 1)
    (hX : X ≤ K) (hF : 0 ≤ F) (hZ : Z ≤ 2*P)
    (hcut : F ≤ (1+B*((exp x)^(3/200:ℝ)/span k))*P + B*((exp x)^(3/200:ℝ)/span k))
    (hl : Z ≤ 4*(1+K) → X-F ≤ D * span k^γ)
    (hflow : π*(P-X)+π*w+R-A*(exp x)^(1/8:ℝ) ≤ f) :
    π/4*|F-X| + π*w + R - Window.lossRate (cost A B K D) (exponent γ) k ≤ f := by
  have he := (span_mem k).1
  exact (sub_le_sub_left (cost_le ha hb hk hd hz hx γ) _).trans
    (paid hk hX hF hZ (by positivity) hu (by positivity) hcut hl hflow)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift
end
