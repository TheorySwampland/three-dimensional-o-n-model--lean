module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Decompose a signed test into two positive windows using a
plateau on the full support. Both pieces are measured by the same
zero-field unit as the tilt and cost at most a volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical NonGaussian MeasureTheory Set
open Collision (Window)

open Metric
open QFTInfra.Foundation (Point radius)

variable {Q : FieldLaw 2} {q f g k : RealTest} {R A B C : ℝ}

def Cost (Q : FieldLaw 2) (A : ℝ) (f : RealTest) : Prop :=
  Window f ∧ (Collision.moment Q [f] [f]).re ≤ A^2

theorem Local.compact (hf : Local R A f) : HasCompactSupport ⇑f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point 2) (2*R))
    fun x hx => ?_
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (hf.1 x h)

theorem Local.enlarge (hf : Local R A f) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    Local (4*R) (2*A) f :=
  ⟨fun x hx => hf.1 _ (by linarith only [hR,hx]),
    fun x => (hf.2 x).trans (by linarith only [hA])⟩

theorem Local.split (hf : Local R A f) (hR : 0 < R) (hA : 0 < A) :
    ∃ g k : RealTest, f = g-k ∧ Window g ∧ Window k ∧
      Local (4*R) (2*A) g ∧ Local (4*R) (2*A) k := by
  have hr : 0 < 4*R := by positivity
  let w := roundTest 0 (s := 0) le_rfl hr
  let k := A • w
  have hw : Window w := roundTest_window 0 le_rfl hr
  have hk : Window k := ⟨hw.1.smul_left,fun x => mul_nonneg hA.le (hw.2 x)⟩
  have h₁ (x) (hx : ‖x‖ ≤ 2*R) : k x = A := by
    have hp : radius x ≤ 4*R := (Collision.Ring.radius_le_two_norm x).trans (by linarith only [hx])
    simp only [k,w,smul_apply,smul_eq_mul,roundTest_eq 0 (s := 0) le_rfl hr hp]
    simp [Probe.base]
  have h₂ : Local (4*R) A k := by
    refine ⟨fun x hx => ?_,fun x => ?_⟩
    · have he := roundTest_zero 0 (s := 0) le_rfl hr (hx.le.trans (Collision.norm_le_radius x))
      simp only [k,w,smul_apply,smul_eq_mul,he,mul_zero]
    · have hl : w x ≤ 1 := (roundTest_le 0 (s := 0) le_rfl hr x).trans_eq (by simp [Probe.base])
      rw [abs_of_nonneg (hk.2 x)]
      exact mul_le_of_le_one_right hA.le hl
  have h₃ : Window (f+k) := by
    refine ⟨hf.compact.add hk.1,fun x => ?_⟩
    rw [add_apply]
    rcases le_or_gt ‖x‖ (2*R) with h|h
    · rw [h₁ _ h]
      linarith only [(abs_le.mp (hf.2 x)).1]
    · rw [hf.1 _ h,zero_add]
      exact hk.2 x
  refine ⟨f+k,k,(add_sub_cancel_right ..).symm,h₃,hk,?_,
    h₂.mono (by linarith only [hA])⟩
  rw [two_mul]
  exact Local.add ⟨fun x hx => hf.1 _ (by linarith only [hR,hx]),hf.2⟩ h₂

variable {μ : FieldLaw 2} {c Δ : ℝ}

def Budget (Q : FieldLaw 2) (R L : ℝ) : Prop :=
  ∀ {f : RealTest} {A : ℝ}, 0 < A → Local (4*R) (2*A) f → Window f →
    Cost Q (L*R^3*A) f

theorem budget (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x)) (hd : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {R : ℝ}, 1 ≤ R → Budget (μ.map fun x => c • x) R L := by
  obtain ⟨C,hC,h⟩ := valued_ball hu hd
  refine ⟨256*(C+1),by linarith only [hC],?_⟩
  intro R hR f A hA hf hw
  have hr : 1 ≤ 4*R := by linarith only [hR]
  have hv := h (zero_lt_one.trans_le hr) (show 0 ≤ 2*A by positivity) f
    (fun y => by
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ closedBall (0:Point 2) (2*(4*R))
      · rw [indicator_of_mem hy,mul_one]
        exact hf.2 y
      · rw [indicator_of_notMem hy,mul_zero]
        rw [mem_closedBall,dist_zero_right] at hy
        rw [hf.1 _ (lt_of_not_ge hy),abs_zero])
  have hp : (4*R)^(3-Δ) ≤ (4*R)^3 :=
    (Real.rpow_le_rpow_of_exponent_le hr (sub_le_self (3:ℝ) hd.1.le)).trans_eq
      (Real.rpow_natCast _ 3)
  have hb : 2 * ‖Probe.valued hu f‖ ≤ 256*(C+1)*R^3*A := by
    have hh : C * (4*R)^(3-Δ) ≤ (C+1) * (4*R)^3 :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hp
        (Real.rpow_nonneg (zero_le_one.trans hr) _) (by positivity)
    refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hh
      (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  refine ⟨hw,?_⟩
  rw [Probe.complex_variance hu hm]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  nlinarith only [sq_nonneg ‖Probe.valued hu f‖]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
