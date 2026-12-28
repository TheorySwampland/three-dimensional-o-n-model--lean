module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Mark
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit

/-! Expose the common surviving leg in the marked averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (Stack link)
open Collision.Odd (Target Between Inside Near fourAt price markedAt foldedAt singleAt
  folded_swap_at kernel_inv_at marked_split_at mark_bound)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {C M T η H ε B r u : ℝ} {S : Stack}

private theorem survivor (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (w : Site) :
    foldedAt S ν z n Γ B P N [(false,w)] [] = singleAt S ν z n Γ B P N w :=
  folded_swap_at S ν z n Γ B P N [(true,w)] []

theorem ReadyAt.mark_single (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ)
    (hB : H ≤ B) (hr : 0 < r) (hc : Γ.Comparable r 16) (hε : 16*r ≤ ε) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p w : Site},
      Target n H B d P N → Between n r w → Inside n r p →
      |markedAt S (ν n) z n Γ B P N [(true,p)] [] w / Γ.kernel 0 (point n w) -
        link (ν n) z n p w / Γ.kernel 0 (point n w) * singleAt S (ν n) z n Γ B P N w| ≤
      32 * price d T * (Γ.rate ε / Γ.rate r) := by
  filter_upwards [h.neutral d hB hr, h.excess d hB hr] with n hn he P N p w ht hw hp
  have ha := he ht (hw.single_excess hε hp) (by norm_num) (by norm_num) (by norm_num)
  have hb := hn ht (hw.single_fit hε hp) (hw.single_reverse hε hp) (by norm_num) (by norm_num) rfl
  rw [survivor, site_pair (h.control.free n)] at hb
  obtain ⟨hk, hkr⟩ := kernel_inv_at hc hw
  rw [marked_split_at]
  simpa [Replica.Free.swap, Replica.Gate.pack] using mark_bound zero_lt_one (Γ.pos hr) hk hkr
    (ha.trans_eq (show _ = price d T * Γ.rate ε * 1 by simp))
    (hb.trans_eq (show _ = price d T * Γ.rate ε * 1 by simp))

theorem ReadyAt.mark_triple (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ)
    (hB : H ≤ B) (hr : 0 < r) (hc : Γ.Comparable r 16) (hε : 16*r ≤ ε) (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p q v w : Site},
      Target n H B d P N → Between n r w → Near n u p q v →
      |markedAt S (ν n) z n Γ B P N [(true,p),(true,q)] [(true,v)] w /
        Γ.rate u / Γ.kernel 0 (point n w) -
        fourAt (ν n) z n Γ u p q v w * singleAt S (ν n) z n Γ B P N w| ≤
      32 * price d T * (Γ.rate ε / Γ.rate r) := by
  filter_upwards [h.neutral d hB hu, h.excess d hB hu] with n hn he P N p q v w ht hw hv
  have ha := he ht (hw.triple_excess hε hv hur) (by norm_num) (by norm_num) (by norm_num)
  have hb := hn ht (hw.triple_fit hε hv hur) (hw.triple_reverse hε hv hur)
    (by norm_num) (by norm_num) rfl
  rw [survivor] at hb
  obtain ⟨hk, hkr⟩ := kernel_inv_at hc hw
  rw [marked_split_at, fourAt]
  exact mark_bound (Γ.pos hu) (Γ.pos hr) hk hkr
    (ha.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u by simp))
    (hb.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
