module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Partition.Uniform
import Mathlib.Tactic.Linarith

/-! # Paying for one arbitrary opening from a linear diagonal bound

The offset in the prefix estimate is chosen from the index at which
the linear bound first holds. This is sufficient for polygon estimates
even before controlling the full sum of all the omitted angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse
open Potential (opening)
open Side (debit)

def base := log (1/2000000)

theorem base_open : exp base ≤ 1/2000000 :=
  (exp_log (by norm_num : (0:ℝ) < 1/2000000)).le

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

theorem Sample.debit (h : Sample S (opening base)) (hs : StripEntropy S M)
    (hf : FlipInvariant S) (he : ExteriorDecay S) (hq : Side.CompactShell S) :
    ∀ k : ℕ, ∃ P : ℝ, 0 ≤ P ∧ ∀ β ∈ Ioc (0:ℝ) (1/2000000), ∀ t : ℝ,
      (∫ s in Potential.band k, Side.debit S β (t+s)) ≤ P * (1+|log β|) := by
  have hb := Potential.opening_valid base_open
  intro k
  obtain ⟨C,hC,hC'⟩ := h k
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC'
  obtain ⟨D,hD,hD'⟩ := Side.family hs hf he hq base base_open k
  let R := C * ((N:ℝ)+1)
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨D*(1+2*R),by positivity,fun β hβ t => ?_⟩
  obtain ⟨w,hw,j,hj,_⟩ := Side.partition hβ
  have hle : (j:ℝ) ≤ |log β| := by
    have hl := congrArg log hj
    rw [opening,log_exp,Window.aperture] at hl
    have hw' : w ≤ 0 := hw.2.trans (log_nonpos (by norm_num) (by norm_num))
    linarith only [hl,hw',neg_le_abs (log β),Nat.cast_nonneg (α := ℝ) j]
  have ht (i : ℕ) : (∫ s in Potential.band k, slope S (opening base i/2) (t+s)) ≤
      R * (((1:ℕ):ℝ)+i) := by
    have hp (m : ℕ) := (half_pos (hb.valid m).1).le
    have hi := integral_mono (slope_integrable hs (hp i) t k)
      (slope_integrable hs (hp (N+i)) t k) (fun s => slope_anti hs (hp _)
        (div_le_div_of_nonneg_right (hb.order (Nat.le_add_left i N)) zero_le_two) (t+s))
    refine hi.trans ((hN (N+i) (Nat.le_add_right ..) t).trans ?_)
    unfold R
    rw [Nat.cast_one,Nat.cast_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) i)]
  have hu := hD' w hw t 1 le_rfl R hR ht (j+1) (Nat.succ_pos j)
  have hn (i : ℕ) : 0 ≤ ∫ s in Potential.band k, Side.debit S (opening w i) (t+s) :=
    integral_nonneg fun _ => Side.debit_nonneg hs hf he _ _
  have ha := Finset.single_le_sum
    (f := fun i => ∫ s in Potential.band k, Side.debit S (opening w i) (t+s))
    (fun i _ => hn i) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  rw [hj] at ha
  refine ha.trans (hu.trans ?_)
  rw [Nat.cast_succ,mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD
  linarith only [abs_nonneg (log β),mul_le_mul_of_nonneg_left hle hR,
    mul_nonneg hR (abs_nonneg (log β))]

theorem SlopeBudget.sample (h : SlopeBudget S) {z : ℝ} (hz : exp z ≤ 1) :
    Sample S (opening z) := by
  intro k
  obtain ⟨C,hC,hC'⟩ := h k
  refine ⟨C*(18+|z|),by positivity,.of_forall fun j t => ?_⟩
  have hb := (Potential.opening_valid hz).valid j
  have ha : opening z j / 2 ∈ Ioc (0:ℝ) 1 :=
    ⟨half_pos hb.1,(half_le_self hb.1.le).trans hb.2⟩
  refine (hC' _ ha t).trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [abs_of_nonpos (log_nonpos ha.1.le ha.2),log_div hb.1.ne' two_ne_zero,opening,
    log_exp,Window.aperture]
  linarith only [neg_le_abs z,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Nat.cast_nonneg (α := ℝ) j,mul_nonneg (abs_nonneg z) (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
