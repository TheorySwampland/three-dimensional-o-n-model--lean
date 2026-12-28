module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Diamond
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! Inverse hyperbolic time in the unit diamond. On a small coordinate
box the rational expressions are regular for every flow time. A fixed
smooth cutoff gives compact test functions on all of spacetime. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Metric QFTInfra.Foundation
open UniqueCFT.Diamond (time minkowski)
open scoped ContDiff Topology

def flowParameter (s : ℝ) : ℝ := -Real.tanh (s / 2)

def flowDenom (s : ℝ) (x : Point 2) : ℝ :=
  1 + 2 * flowParameter s * x 0 + flowParameter s ^ 2 * minkowski x x

def flowFactor (s : ℝ) (x : Point 2) : ℝ :=
  (1 - flowParameter s ^ 2) / flowDenom s x

def flowOffset (s : ℝ) (x : Point 2) : ℝ :=
  (flowParameter s * (1 + minkowski x x) + 2 * flowParameter s ^ 2 * x 0) / flowDenom s x

def flowPoint (s : ℝ) (x : Point 2) : Point 2 :=
  flowFactor s x • x + flowOffset s x • time

def flowCut : ContDiffBump (0 : Point 2) := ⟨1/4, 1/3, by norm_num, by norm_num⟩

def flowValue (Δ s : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  flowCut x * flowFactor s x ^ (3 - Δ) * f (flowPoint s x)

@[simp] theorem flowParameter_zero : flowParameter 0 = 0 := by simp [flowParameter]
@[simp] theorem flowDenom_zero (x : Point 2) : flowDenom 0 x = 1 := by simp [flowDenom]
@[simp] theorem flowFactor_zero (x : Point 2) : flowFactor 0 x = 1 := by simp [flowFactor]
@[simp] theorem flowOffset_zero (x : Point 2) : flowOffset 0 x = 0 := by simp [flowOffset]
@[simp] theorem flowPoint_zero (x : Point 2) : flowPoint 0 x = x := by simp [flowPoint]

theorem flowDenom_pos (s : ℝ) {x : Point 2} (hx : x ∈ closedBall (0 : Point 2) (1/3)) :
    0 < flowDenom s x := by
  have hx' : ‖x‖ ≤ 1/3 := by simpa using hx
  have hq : |flowParameter s| ≤ 1 := by
    rw [flowParameter, abs_neg]
    exact (Real.abs_tanh_lt_one _).le
  have ht (j : Fin 3) : |flowParameter s * x j| ≤ 1/3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans ((norm_le_pi_norm x j).trans hx')
  have hp (j : Fin 3) : (flowParameter s * x j) ^ 2 ≤ (1/3 : ℝ)^2 :=
    sq_le_sq.mpr ((ht j).trans (le_abs_self _))
  unfold flowDenom minkowski
  nlinarith only [(abs_le.mp (ht 0)).1, hp 1, hp 2, sq_nonneg (flowParameter s * x 0)]

theorem flowFactor_pos (s : ℝ) {x : Point 2} (hx : x ∈ closedBall (0 : Point 2) (1/3)) :
    0 < flowFactor s x := by
  apply div_pos _ (flowDenom_pos s hx)
  rw [flowParameter, neg_sq]
  exact sub_pos.mpr (Real.tanh_sq_lt_one _)

theorem parameter_smooth : ContDiff ℝ ∞ flowParameter := by
  unfold flowParameter
  simp only [Real.tanh_eq_sinh_div_cosh]
  have h : ContDiff ℝ ∞ (fun s : ℝ => s / 2) := by fun_prop
  exact (h.sinh.div h.cosh fun _ => (Real.cosh_pos _).ne').neg

theorem denom_smooth : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => flowDenom p.1 p.2) := by
  have h := parameter_smooth
  unfold flowDenom minkowski
  fun_prop

theorem factor_smooth {p : ℝ × Point 2} (hd : flowDenom p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Point 2 => flowFactor z.1 z.2) p :=
  (contDiffAt_const.sub ((parameter_smooth.comp contDiff_fst).contDiffAt.pow 2)).div
    denom_smooth.contDiffAt hd

theorem point_smooth {p : ℝ × Point 2} (hd : flowDenom p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Point 2 => flowPoint z.1 z.2) p := by
  have h := parameter_smooth
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × Point 2 => flowOffset z.1 z.2) p := by
    unfold flowOffset minkowski
    refine ContDiffAt.div ?_ denom_smooth.contDiffAt hd
    fun_prop
  exact ((factor_smooth hd).smul contDiffAt_snd).add (hc.smul contDiffAt_const)

theorem value_smooth (Δ : ℝ) (f : RealTest) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => flowValue Δ p.1 f p.2) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p.2 ∈ tsupport ⇑flowCut
  · rw [flowCut.tsupport_eq] at hp
    have hd : flowDenom p.1 p.2 ≠ 0 := (flowDenom_pos p.1 hp).ne'
    exact ((flowCut.contDiff.comp contDiff_snd).contDiffAt.mul
      ((factor_smooth hd).rpow_const_of_ne (flowFactor_pos p.1 hp).ne')).mul
        (f.smooth'.contDiffAt.comp p (point_smooth hd))
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hp)] with z hz
  simp only [flowValue, hz, Pi.zero_apply, zero_mul]

theorem value_support (Δ s : ℝ) (f : RealTest) :
    tsupport (flowValue Δ s f) ⊆ tsupport ⇑flowCut :=
  (tsupport_mul_subset_left (f := fun x => flowCut x * flowFactor s x ^ (3 - Δ))
    (g := fun x => f (flowPoint s x))).trans tsupport_mul_subset_left

def flow (Δ s : ℝ) (f : RealTest) : RealTest :=
  (HasCompactSupport.toSchwartzMap
    (flowCut.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (value_support Δ s f)) ((value_smooth Δ f).comp (contDiff_const.prodMk contDiff_id)))

theorem flow_apply (Δ s : ℝ) (f : RealTest) (x : Point 2) :
    flow Δ s f x = flowCut x * flowFactor s x ^ (3 - Δ) * f (flowPoint s x) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
