module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The moving Taylor polynomial and the stationary reference are
evaluated on the same parametrized path. The reference defect is only
charged through its integral, so pointwise derivative bounds on the
reference error are unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set MeasureTheory

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {v v' : ℝ → E} {L : ℝ}

/-- The path runs from the meeting point to the actual base point. -/
structure Curve (v v' : ℝ → E) (L : ℝ) : Prop where
  finish : v 1 = 0
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' t) t
  speed : ∀ t ∈ Icc (0 : ℝ) 1, ‖v' t‖ ≤ L

theorem Curve.nonneg (h : Curve v v' L) : 0 ≤ L :=
  (norm_nonneg _).trans (h.speed 0 (left_mem_Icc.mpr zero_le_one))

theorem Curve.bound (h : Curve v v' L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ ≤ L := by
  have hu (u : ℝ) (hu : u ∈ Icc t 1) : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1, hu.2⟩
  have hs := norm_sub_le_integral_of_norm_deriv_le_of_le (f := v) (B := fun _ => L) ht.2
    (fun u hm => (h.deriv u (hu u hm)).continuousAt.continuousWithinAt)
    (fun u hm => (h.deriv u (hu u (Ioo_subset_Icc_self hm))).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun u hm => by
      have hi := hu u (Ioo_subset_Icc_self hm)
      rw [(h.deriv u hi).deriv]
      exact h.speed u hi) intervalIntegrable_const
  rw [h.finish, zero_sub, norm_neg, intervalIntegral.integral_const, smul_eq_mul] at hs
  exact hs.trans (mul_le_of_le_one_left h.nonneg (sub_le_self _ ht.1))

/-- One table weight, or the finite-dimensional drift. The two fields
record the same control operator at the two moving table values. -/
structure Row (E T : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] where
  actual : E → T
  reference : ℝ → T
  field : ℝ → E →L[ℝ] T
  fixed : ℝ → E →L[ℝ] T
  error : ℝ → T

namespace Row

def gap (a : Row E T) (v : ℝ → E) (t : ℝ) : ℝ :=
  ‖a.actual (v t) - a.reference t‖

def defect (a : Row E T) (v : ℝ → E) (t : ℝ) : ℝ :=
  ‖fderiv ℝ a.actual (v t) - a.field t‖

structure Along (a : Row E T) (v v' : ℝ → E) : Prop where
  moving : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ a.actual (v t)
  stationary : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt a.reference (a.fixed t (v' t) + a.error t) t
  integrable : IntervalIntegrable (fun t => ‖a.error t‖) volume 0 1

variable {a : Row E T}

theorem Along.derivative (h : a.Along v v') (hv : Curve v v' L)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => a.actual (v u) - a.reference u)
      (fderiv ℝ a.actual (v t) (v' t) - (a.fixed t (v' t) + a.error t)) t :=
  ((h.moving t ht).hasFDerivAt.comp_hasDerivAt t (hv.deriv t ht)).sub (h.stationary t ht)

theorem Along.continuous (h : a.Along v v') (hv : Curve v v' L) :
    ContinuousOn (a.gap v) (Icc 0 1) :=
  fun _ ht => (h.derivative hv ht).continuousAt.norm.continuousWithinAt

/-- Subtract the two controlled derivatives before integrating. Only
the difference of the fields uses the possibly weaker weight `H`. -/
theorem Along.compare (h : a.Along v v') (hv : Curve v v' L) {A K : ℝ} {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc 0 1)) (hA : 0 ≤ A)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a.defect v t ≤ A)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, ‖a.field t - a.fixed t‖ ≤ K * H t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.gap v t ≤ a.gap v 0 + A * L + (∫ u in (0 : ℝ)..1, ‖a.error u‖) +
      K * L * (∫ u in (0 : ℝ)..t, H u) := by
  let F (u : ℝ) := a.actual (v u) - a.reference u
  have hu : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have he := h.integrable.mono_set (c := 0) (d := t)
    (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact hu)
  have hi := ((hH.mono hu).intervalIntegrable_of_Icc (μ := volume) ht.1).const_mul (K * L)
  have hc : IntervalIntegrable (fun _ : ℝ => A * L) volume 0 t := intervalIntegrable_const
  have hd (u : ℝ) (hm : u ∈ Ioo 0 t) :
      ‖deriv F u‖ ≤ A * L + ‖a.error u‖ + K * L * H u := by
    have hu' := hu (Ioo_subset_Icc_self hm)
    have hb := (norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ a.actual (v u))
      (a.field u) (a.fixed u)).trans (add_le_add (ha u hu') (hk u hu'))
    unfold F
    rw [(h.derivative hv hu').deriv, ← sub_sub, ← sub_apply]
    refine (norm_sub_le _ _).trans ((add_le_add
      ((fderiv ℝ a.actual (v u) - a.fixed u).le_of_opNorm_le_of_le
        hb (hv.speed u hu')) le_rfl).trans_eq ?_)
    ring
  have hm := norm_sub_le_integral_of_norm_deriv_le_of_le (f := F) ht.1
    (fun _ hu' => (h.derivative hv (hu hu')).continuousAt.continuousWithinAt)
    (fun _ hu' => (h.derivative hv (hu (Ioo_subset_Icc_self hu'))).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall hd) ((hc.add he).add hi)
  rw [intervalIntegral.integral_add (hc.add he) hi, intervalIntegral.integral_add hc he,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul] at hm
  have hpre := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun u => norm_nonneg (a.error u)) h.integrable
  change ‖F t‖ ≤ ‖F 0‖ + _ + _ + _
  linarith only [hm, hpre, norm_sub_norm_le (F t) (F 0),
    mul_le_of_le_one_left (mul_nonneg hA hv.nonneg) ht.2]

end Row
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
