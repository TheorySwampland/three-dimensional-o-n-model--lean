module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! The log-supermodularity criterion for amplitude-dependent
partition functions. Along two parallel increasing changes of the
amplitudes the upper couplings and their increments both dominate
the lower ones. Integrate the ordering of the log derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open Set Real
open scoped unitInterval

variable {E : Type}

def vary (A d : E → ℝ) (s : ℝ) (e : E) : ℝ := A e + s * d e

@[simp] theorem vary_zero (A d : E → ℝ) : vary A d 0 = A := by ext; simp [vary]

@[simp] theorem vary_one_sub (A B : E → ℝ) : vary A (B-A) 1 = B := by
  ext
  simp [vary]

theorem vary_nonneg {A d : E → ℝ} (ha : 0 ≤ A) (hd : 0 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ vary A d s := fun e => add_nonneg (ha e) (mul_nonneg hs (hd e))

theorem vary_le {A B d D : E → ℝ} (ha : A ≤ B) (hd : d ≤ D) {s : ℝ} (hs : 0 ≤ s) :
    vary A d s ≤ vary B D s :=
  fun e => add_le_add (ha e) (mul_le_mul_of_nonneg_left (hd e) hs)

theorem compare_endpoints {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ I, 0 ≤ f' t) : f 0 ≤ f 1 := by
  have hm : MonotoneOn f I :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => h t (interior_subset ht)
  exact hm unitInterval.zero_mem unitInterval.one_mem zero_le_one

variable [Fintype E]

theorem partition_lattice (Z : (E → ℝ) → ℝ) (m : (E → ℝ) → E → ℝ)
    (hZ : ∀ A, 0 < Z A) (hm : ∀ A, 0 ≤ A → 0 ≤ m A)
    (hmono : ∀ A B, 0 ≤ A → A ≤ B → m A ≤ m B)
    (hd : ∀ A d s, HasDerivAt (fun t => log (Z (vary A d t)))
      (∑ e, d e * m (vary A d s) e) s)
    {L A B U : E → ℝ} (hl : 0 ≤ L) (ha : L ≤ A) (hb : L ≤ B)
    (hu : A-L ≤ U-B) : Z A * Z B ≤ Z L * Z U := by
  have he := compare_endpoints (fun s => (hd B (U-B) s).sub (hd L (A-L) s)) (by
    intro s hs
    apply sub_nonneg.mpr
    have hx := vary_nonneg hl (sub_nonneg.mpr ha) hs.1
    have hy := hmono _ _ hx (vary_le hb hu hs.1)
    refine Finset.sum_le_sum fun e _ => mul_le_mul (hu e) (hy e) (hm _ hx e)
      (((sub_nonneg.mpr ha).trans hu) e))
  simp only [Pi.sub_apply,vary_zero,vary_one_sub] at he
  rw [← log_le_log_iff (mul_pos (hZ A) (hZ B)) (mul_pos (hZ L) (hZ U)),
    log_mul (hZ A).ne' (hZ B).ne',log_mul (hZ L).ne' (hZ U).ne']
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end
