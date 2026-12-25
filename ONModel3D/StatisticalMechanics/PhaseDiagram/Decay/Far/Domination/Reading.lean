module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Kernel
import Mathlib.Tactic

/-! The kernel of the paths in the field of the observed spins against a bounded function of
a bilinear reading which does not see the axis, arrival/project.md (3). The bounded
function is a uniform limit of smooth ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Function Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins vectors)
open Cut (IsBlind)
open scoped InnerProductSpace

/-- A bounded even function of a real reading. -/
def small (s : ℝ) : ℝ := |s| / (1 + |s|)

theorem small_nonneg (s : ℝ) : 0 ≤ small s := by unfold small; positivity

theorem continuous_small : Continuous small :=
  continuous_abs.div₀ (continuous_const.add continuous_abs) fun s => by positivity

theorem small_le (s : ℝ) : small s ≤ min 1 |s| := by
  have h := abs_nonneg s
  rw [small, le_min_iff, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem min_le_small (s : ℝ) : min 1 |s| ≤ 2 * small s := by
  have h := abs_nonneg s
  rw [small, mul_div_assoc', le_div_iff₀ (by positivity)]
  rcases le_total 1 |s| with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; nlinarith

/-- The function grows at most linearly along multiples. -/
theorem small_scale {s t c : ℝ} (hc : 1 ≤ c) (h : |s| ≤ c * |t|) : small s ≤ c * small t := by
  have hs := abs_nonneg s
  have ht := abs_nonneg t
  rw [small, small, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hs ht, mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hs ht)]

/-- The smooth functions which approximate it. -/
def smooth (δ s : ℝ) : ℝ := √(s ^ 2 + δ ^ 2) / (1 + √(s ^ 2 + δ ^ 2))

theorem smooth_nonneg (δ s : ℝ) : 0 ≤ smooth δ s := by unfold smooth; positivity

theorem contDiff_smooth {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (smooth δ) := by
  have h1 : ContDiff ℝ 1 fun s : ℝ => √(s ^ 2 + δ ^ 2) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun s => by positivity
  exact h1.div (contDiff_const.add h1) fun s => by positivity

theorem abs_smooth_sub_le {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : |smooth δ s - small s| ≤ δ := by
  have h0 := abs_nonneg s
  have h1 : |s| ≤ √(s ^ 2 + δ ^ 2) := Real.abs_le_sqrt (by nlinarith)
  have h2 : √(s ^ 2 + δ ^ 2) ≤ |s| + δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs s, mul_nonneg h0 hδ.le]
  set r := √(s ^ 2 + δ ^ 2) with hr
  have h4 : 0 ≤ r - |s| := sub_nonneg.mpr h1
  have h5 : 0 ≤ r := h0.trans h1
  have h3 : smooth δ s - small s = (r - |s|) / ((1 + r) * (1 + |s|)) := by
    rw [smooth, small, ← hr, div_sub_div _ _ (by positivity) (by positivity)]
    congr 1
    ring
  rw [h3, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h5 h0, mul_nonneg hδ.le (mul_nonneg h5 h0), mul_nonneg hδ.le h5,
    mul_nonneg hδ.le h0]

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {S : Finset V}
  {D : (V → SpinSpace N) → ℝ} {e : SpinSpace N}

/-- Two legs on an axis dominate the kernel against a bounded function of a reading which
does not see the axis. -/
theorem mean_small_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1)
    (hD : ContDiff ℝ 1 D) (hDS : DependsOn D (S : Set V)) (hb : IsBlind e D)
    {x : V} (hx : x ∉ S) (y : V) :
    mean (spins J 0) (fun σ : V → Spin N => small (D (vectors σ)) * kernel J S x y σ) ≤
      mean (spins J 0) fun σ : V → Spin N => small (D (vectors σ)) * (coord e x σ * coord e y σ) := by
  have cH := Markov.continuous_spins (N := N) J 0
  have cD : Continuous fun σ : V → Spin N => D (vectors σ) :=
    hD.continuous.comp Markov.continuous_vectors
  have ck := continuous_kernel (N := N) hJ0 S x y
  have cc : Continuous fun σ : V → Spin N => coord e x σ * coord e y σ :=
    (continuous_coord e x).fun_mul (continuous_coord e y)
  have cs : Continuous fun σ : V → Spin N => small (D (vectors σ)) := continuous_small.comp cD
  obtain ⟨B', hB'⟩ := (isCompact_univ (X := V → Spin N)).exists_bound_of_continuousOn
    (ck.fun_sub cc).continuousOn
  let B := |B'|
  have hB0 : 0 ≤ B := abs_nonneg B'
  have hB (σ : V → Spin N) : |kernel J S x y σ - coord e x σ * coord e y σ| ≤ B :=
    (hB' σ (Set.mem_univ σ)).trans (le_abs_self B')
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (B + 1)
  have hδ : 0 < δ := by positivity
  have hδB : δ * B ≤ ε := by
    simp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have cm : Continuous fun σ : V → Spin N => smooth δ (D (vectors σ)) :=
    (contDiff_smooth hδ).continuous.comp cD
  have h1 := mean_kernel_le (J := J) (S := S) (F := fun y => smooth δ (D y)) hJ hJ0 he
    ((contDiff_smooth hδ).comp hD) (fun _ => smooth_nonneg _ _)
    (fun y z h => congrArg (smooth δ) (hDS h)) (fun y x t => congrArg (smooth δ) (hb y x t)) hx y
  have h2 : mean (spins J 0) (fun σ : V → Spin N => (small (D (vectors σ)) - smooth δ (D (vectors σ))) *
      (kernel J S x y σ - coord e x σ * coord e y σ)) ≤ ε := by
    refine (mean_mono cH ((cs.fun_sub cm).fun_mul (ck.fun_sub cc)) continuous_const fun σ => ?_).trans_eq
      (mean_const cH ε)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul (abs_smooth_sub_le hδ _) (hB σ) (abs_nonneg _) hδ.le).trans hδB
  have h3 : mean (spins J 0) (fun σ : V → Spin N => (small (D (vectors σ)) - smooth δ (D (vectors σ))) *
      (kernel J S x y σ - coord e x σ * coord e y σ)) =
      (mean (spins J 0) (fun σ => small (D (vectors σ)) * kernel J S x y σ) -
        mean (spins J 0) fun σ => small (D (vectors σ)) * (coord e x σ * coord e y σ)) -
      (mean (spins J 0) (fun σ => smooth δ (D (vectors σ)) * kernel J S x y σ) -
        mean (spins J 0) fun σ => smooth δ (D (vectors σ)) * (coord e x σ * coord e y σ)) := by
    rw [← mean_sub _ (cs.fun_mul ck) (cs.fun_mul cc) cH, ← mean_sub _ (cm.fun_mul ck) (cm.fun_mul cc) cH,
      ← mean_sub _ ((cs.fun_mul ck).fun_sub (cs.fun_mul cc)) ((cm.fun_mul ck).fun_sub (cm.fun_mul cc)) cH]
    exact congrArg _ (funext fun σ => by ring)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
