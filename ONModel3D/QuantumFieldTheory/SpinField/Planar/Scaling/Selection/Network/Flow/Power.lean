module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Weighted powers of one matrix as an analytic function into bounded
sequences. They are the solution of a linear equation with a delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open BoundedContinuousFunction Filter
open scoped Ring Topology

/-- Bounded sequences. -/
def Seq (E : Type*) [NormedAddCommGroup E] := ℕ →ᵇ E

section
variable {E : Type*} [NormedAddCommGroup E]

instance : NormedAddCommGroup (Seq E) := inferInstanceAs (NormedAddCommGroup (ℕ →ᵇ E))
instance [NormedSpace ℝ E] : NormedSpace ℝ (Seq E) := inferInstanceAs (NormedSpace ℝ (ℕ →ᵇ E))
instance [CompleteSpace E] : CompleteSpace (Seq E) := inferInstanceAs (CompleteSpace (ℕ →ᵇ E))
instance : CoeFun (Seq E) fun _ => ℕ → E := ⟨fun f n => (show ℕ →ᵇ E from f) n⟩

@[ext] theorem Seq.ext {x y : Seq E} (h : ∀ n, x n = y n) : x = y :=
  BoundedContinuousFunction.ext h

theorem Seq.norm_apply (y : Seq E) (n : ℕ) : ‖y n‖ ≤ ‖y‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (show ℕ →ᵇ E from y) n

/-- The value at one place. -/
def Seq.eval [NormedSpace ℝ E] (n : ℕ) : Seq E →L[ℝ] E :=
  LinearMap.mkContinuous ⟨⟨fun y => y n,fun _ _ => rfl⟩,fun _ _ => rfl⟩ 1 fun y => by
    rw [one_mul]
    exact Seq.norm_apply y n

end

/-- Turn a pointwise bound into a bounded sequence. -/
def Seq.of {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) : Seq E :=
  ofNormedAddCommGroupDiscrete f C h

theorem Seq.norm_of {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖f n‖ ≤ C) : ‖Seq.of f C h‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr h

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem analytic_apply {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {o : V}
    {f : V → E →L[ℝ] F} {g : V → E} (hf : AnalyticAt ℝ f o) (hg : AnalyticAt ℝ g o) :
    AnalyticAt ℝ (fun v => f v (g v)) o :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp (hf.prod hg)

/-- One value of a delayed sequence. -/
def shifted (θ : ℝ) (S : A) (y : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => θ • (y n * S)

theorem shifted_norm (θ : ℝ) (S : A) (y : Seq A) (n : ℕ) :
    ‖shifted θ S y n‖ ≤ |θ| * ‖S‖ * ‖y‖ := by
  cases n with
  | zero => change ‖(0 : A)‖ ≤ _; rw [norm_zero]; positivity
  | succ n =>
    change ‖θ • (y n * S)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,mul_assoc,mul_comm ‖S‖]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (y.norm_apply n) (norm_nonneg _))) (abs_nonneg _)

/-- Move a sequence by one place and multiply it by `S`. -/
def delay (θ : ℝ) : A →L[ℝ] Seq A →L[ℝ] Seq A :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun S y => Seq.of (shifted θ S y) (|θ| * ‖S‖ * ‖y‖) (shifted_norm θ S y))
      (fun S S' y => by
        ext n
        cases n with
        | zero => exact (add_zero (0 : A)).symm
        | succ n =>
          change θ • (y n * (S + S')) = θ • (y n * S) + θ • (y n * S')
          rw [mul_add,smul_add])
      (fun a S y => by
        ext n
        cases n with
        | zero => exact (smul_zero a).symm
        | succ n =>
          change θ • (y n * (a • S)) = a • (θ • (y n * S))
          rw [mul_smul_comm,smul_comm])
      (fun S y z => by
        ext n
        cases n with
        | zero => exact (add_zero (0 : A)).symm
        | succ n =>
          change θ • ((y n + z n) * S) = θ • (y n * S) + θ • (z n * S)
          rw [add_mul,smul_add])
      (fun a S y => by
        ext n
        cases n with
        | zero => exact (smul_zero a).symm
        | succ n =>
          change θ • ((a • y n) * S) = a • (θ • (y n * S))
          rw [smul_mul_assoc,smul_comm])) |θ| fun S y =>
    Seq.norm_of (by positivity) (shifted_norm θ S y)

theorem delay_apply (θ : ℝ) (S : A) (y : Seq A) (n : ℕ) : delay θ S y n = shifted θ S y n := rfl

theorem delay_norm (θ : ℝ) (S : A) : ‖delay θ S‖ ≤ |θ| * ‖S‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y =>
    Seq.norm_of (by positivity) (shifted_norm θ S y)

/-- The first entry of a sequence. -/
def head (S : A) : ℕ → A
  | 0 => S
  | _+1 => 0

omit [NormedAlgebra ℝ A] in
theorem head_norm (S : A) (n : ℕ) : ‖head S n‖ ≤ ‖S‖ := by
  cases n with
  | zero => exact le_rfl
  | succ n => change ‖(0 : A)‖ ≤ _; rw [norm_zero]; exact norm_nonneg _

/-- The sequence which is `S` at zero and vanishes elsewhere. -/
def start : A →L[ℝ] Seq A :=
  LinearMap.mkContinuous
    { toFun := fun S => Seq.of (head S) ‖S‖ (head_norm S)
      map_add' := fun S S' => by
        ext n
        cases n with
        | zero => rfl
        | succ n => exact (add_zero (0 : A)).symm
      map_smul' := fun a S => by
        ext n
        cases n with
        | zero => rfl
        | succ n => exact (smul_zero a).symm } 1 fun S => by
    rw [one_mul]
    exact Seq.norm_of (norm_nonneg S) (head_norm S)

/-- The sequence of the weighted powers of one matrix. -/
def powers (θ : ℝ) (S : A) : Seq A :=
  (ContinuousLinearMap.id ℝ (Seq A) - delay θ S)⁻¹ʳ (start S)

variable [CompleteSpace A] {θ : ℝ} {S : A}

theorem delay_unit (h : |θ| * ‖S‖ < 1) :
    IsUnit (ContinuousLinearMap.id ℝ (Seq A) - delay θ S) :=
  isUnit_one_sub_of_norm_lt_one (x := delay θ S) ((delay_norm θ S).trans_lt h)

theorem powers_apply (h : |θ| * ‖S‖ < 1) (n : ℕ) : powers θ S n = θ^n • S^(n+1) := by
  have hb (n : ℕ) : ‖θ^n • S^(n+1)‖ ≤ ‖S‖ := by
    rw [norm_smul,norm_pow,Real.norm_eq_abs]
    calc
      _ ≤ |θ|^n * ‖S‖^(n+1) :=
        mul_le_mul_of_nonneg_left (norm_pow_le' S n.succ_pos) (by positivity)
      _ = (|θ| * ‖S‖)^n * ‖S‖ := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) h.le)
  let y : Seq A := Seq.of (fun n => θ^n • S^(n+1)) ‖S‖ hb
  have hy : (ContinuousLinearMap.id ℝ (Seq A) - delay θ S) y = start S := by
    ext n
    cases n with
    | zero =>
      change θ^0 • S^(0+1) - 0 = S
      rw [pow_zero,one_smul,zero_add,pow_one,sub_zero]
    | succ n =>
      change θ^(n+1) • S^(n+1+1) - θ • ((θ^n • S^(n+1)) * S) = 0
      rw [smul_mul_assoc,smul_smul,← pow_succ S,← pow_succ' θ,sub_self]
  have he : powers θ S = y := by
    rw [powers,← hy]
    exact congrArg (fun L : Seq A →L[ℝ] Seq A => L y)
      (Ring.inverse_mul_cancel _ (delay_unit h))
  rw [he]
  rfl

theorem powers_analytic (h : |θ| * ‖S‖ < 1) : AnalyticAt ℝ (powers θ) S := by
  have h₀ : AnalyticAt ℝ (fun S : A => delay θ S) S := (delay (A := A) θ).analyticAt S
  have h₁ : AnalyticAt ℝ (fun S : A => ContinuousLinearMap.id ℝ (Seq A) - delay θ S) S :=
    analyticAt_const.sub h₀
  obtain ⟨u,hu⟩ := delay_unit h
  have h₂ : AnalyticAt ℝ Ring.inverse (ContinuousLinearMap.id ℝ (Seq A) - delay θ S) :=
    hu ▸ analyticAt_inverse u
  have h₃ : AnalyticAt ℝ (fun S : A =>
      (ContinuousLinearMap.id ℝ (Seq A) - delay θ S)⁻¹ʳ) S := h₂.comp_of_eq h₁ rfl
  exact analytic_apply h₃ ((start (A := A)).analyticAt S)

omit [CompleteSpace A] in
theorem pow_deriv (m : ℕ) :
    HasFDerivAt (fun S : A => S^m) ((m:ℝ) • ContinuousLinearMap.id ℝ A) 1 := by
  induction m with
  | zero =>
    have h := hasFDerivAt_const (𝕜 := ℝ) (1 : A) (1 : A)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun S => pow_zero S)
    ext x
    simp
  | succ m ih =>
    have hm := ih.mul' (hasFDerivAt_id (𝕜 := ℝ) (1 : A))
    refine (hm.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun S => pow_succ S m)
    ext x
    simp [add_smul,add_comm]

/-- The first variation of the powers at the identity. -/
theorem powers_deriv (h : |θ| * ‖(1 : A)‖ < 1) (s : A) (n : ℕ) :
    fderiv ℝ (powers θ) 1 s n = ((n+1:ℝ) * θ^n) • s := by
  let E : Seq A →L[ℝ] A := Seq.eval n
  have hd := (powers_analytic h).differentiableAt.hasFDerivAt
  have hev : (fun S : A => E (powers θ S)) =ᶠ[𝓝 1] fun S => θ^n • S^(n+1) := by
    have hc : Tendsto (fun S : A => |θ| * ‖S‖) (𝓝 1) (𝓝 (|θ| * ‖(1 : A)‖)) :=
      (continuous_norm.tendsto _).const_mul _
    filter_upwards [hc.eventually_lt_const h] with S hS
    exact powers_apply hS n
  have h₁ := (E.hasFDerivAt (x := powers θ 1)).comp (1 : A) hd
  have h₂ := ((pow_deriv (A := A) (n+1)).const_smul (θ^n)).congr_of_eventuallyEq hev
  have h₃ := congrArg (fun L : A →L[ℝ] A => L s) (h₁.unique h₂)
  change fderiv ℝ (powers θ) 1 s n = θ^n • (((n+1:ℕ):ℝ) • s) at h₃
  rw [h₃,smul_smul,mul_comm]
  push_cast
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
