module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The shell series is charged either to a short wing, with a logarithm,
or to a small cutoff, with an unmodified power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

namespace Shell

variable {S : Finset Sweep.Site → ℝ} {M α C p₀ r d v w : ℝ}

def factor (C α : ℝ) := (2*C*2560^α)*Sum.D ratio α

theorem factor_nonneg (hC : 0 ≤ C) (hα : 0 < α) : 0 ≤ factor C α :=
  mul_nonneg (by positivity) (Sum.D_pos ratio_pos ratio_lt hα).le

theorem bounds (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hf : Inner.FlipInvariant S) (hl : Local S α p₀ C) (hC : 0 ≤ C) (hα : 0 < α)
    (hr : 0 < r) (hv : 0 < v) (hw : 0 ≤ w) (hd : 0 < d) (hu : d ≤ 24/25)
    (hm : min v d ≤ 1/10000000) (hp : 2560*min v d ≤ p₀) :
    drop S r v w d ≤ factor C α*d^α ∧
    (v ≤ 1 → drop S r v w d ≤ factor C α*v^α*(1+|Real.log v|)) := by
  let f (n : ℕ) := drop S r v w (d*ratio^n)
  have hlim : Tendsto (fun n : ℕ => d*ratio^n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => mul_pos hd (pow_pos ratio_pos n)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt).const_mul d
  have ht : Tendsto f atTop (𝓝 0) := (drop_tendsto hs hr hv.le hw).comp hlim
  have hb (n : ℕ) : f n - f (n+1) ≤ (2*C*2560^α)*(min v (d*ratio^n))^α := by
    have ha := mul_pos hd (pow_pos ratio_pos n)
    have hu' : d*ratio^n ≤ d :=
      mul_le_of_le_one_right hd.le (pow_le_one₀ ratio_pos.le ratio_lt.le)
    have hm' : min v (d*ratio^n) ≤ min v d := min_le_min le_rfl hu'
    unfold f
    rw [pow_succ,← mul_assoc,drop_sub S hr (mul_le_of_le_one_right ha.le ratio_lt.le)]
    exact estimate hs he hf hl hr hv ha (hu'.trans hu) (hm'.trans hm)
      ((mul_le_mul_of_nonneg_left hm' (by norm_num)).trans hp) w
  have hc : 0 ≤ 2*C*2560^α := by positivity
  constructor
  · simpa only [f,factor,pow_zero,mul_one] using Sum.long ratio_pos ratio_lt hα hc hv hd ht hb
  intro hv'
  simpa only [f,factor,pow_zero,mul_one] using
    Sum.short ratio_pos ratio_lt hα hc hv hv' hd (by linarith only [hu]) ht hb

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
