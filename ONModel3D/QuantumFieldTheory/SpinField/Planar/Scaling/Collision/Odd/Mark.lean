module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Mark.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Four.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Link
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Passage

/-! Remove the neutral group before adding the innermost shell.
The surviving one-leg reading is common to the two estimates, and
the three-leg normalization cancels the additional negative-leg cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (Stack factor factor_pos link)

variable {ν : State} {z : UnitFn} {Δ C M T η H ε B r u : ℝ} {S : Stack}

private theorem survivor (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (w : Site) :
    folded S ν z n Δ B P N [(false,w)] [] = single S ν z n Δ B P N w :=
  folded_swap S ν z n Δ B P N [(true,w)] []

theorem Ready.mark_single (h : Ready ν z Δ C M T η H ε S) (d : ℕ)
    (hB : H ≤ B) (hr : 0 < r) (hε : 16*r ≤ ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {p w : Site},
      Target n H B d P N → Between n r w → Inside n r p →
      |marked S ν z n Δ B P N [(true,p)] [] w / powerKernel Δ 0 (point n w) -
        link ν z n p w / powerKernel Δ 0 (point n w) * single S ν z n Δ B P N w| ≤
      32 * price d T * (factor Δ ε / factor Δ r) := by
  filter_upwards [h.neutral d hB hr, h.excess d hB hr] with n hn he P N p w ht hw hp
  have ha := he ht (hw.single_excess hε hp) (by norm_num) (by norm_num) (by norm_num)
  have hb := hn ht (hw.single_fit hε hp) (hw.single_reverse hε hp) (by norm_num) (by norm_num) rfl
  rw [survivor, Cloud.site_pair h.regular.free] at hb
  obtain ⟨hk, hkr⟩ := kernel_inv h.regular hw
  rw [marked_split]
  simpa [Replica.Free.swap, Replica.Gate.pack] using mark_bound zero_lt_one (factor_pos Δ hr) hk hkr
    (ha.trans_eq (show _ = price d T * factor Δ ε * 1 by simp))
    (hb.trans_eq (show _ = price d T * factor Δ ε * 1 by simp))

theorem Ready.mark_triple (h : Ready ν z Δ C M T η H ε S) (d : ℕ)
    (hB : H ≤ B) (hr : 0 < r) (hε : 16*r ≤ ε) (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {p q v w : Site},
      Target n H B d P N → Between n r w → Near n u p q v →
      |marked S ν z n Δ B P N [(true,p),(true,q)] [(true,v)] w /
        factor Δ u / powerKernel Δ 0 (point n w) -
        four ν z n Δ u p q v w * single S ν z n Δ B P N w| ≤
      32 * price d T * (factor Δ ε / factor Δ r) := by
  filter_upwards [h.neutral d hB hu, h.excess d hB hu] with n hn he P N p q v w ht hw hv
  have ha := he ht (hw.triple_excess hε hv hur) (by norm_num) (by norm_num) (by norm_num)
  have hb := hn ht (hw.triple_fit hε hv hur) (hw.triple_reverse hε hv hur)
    (by norm_num) (by norm_num) rfl
  rw [survivor] at hb
  obtain ⟨hk, hkr⟩ := kernel_inv h.regular hw
  rw [marked_split, four]
  exact mark_bound (factor_pos Δ hu) (factor_pos Δ hr) hk hkr
    (ha.trans_eq (show _ = price d T * factor Δ ε * factor Δ u by simp))
    (hb.trans_eq (show _ = price d T * factor Δ ε * factor Δ u by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
