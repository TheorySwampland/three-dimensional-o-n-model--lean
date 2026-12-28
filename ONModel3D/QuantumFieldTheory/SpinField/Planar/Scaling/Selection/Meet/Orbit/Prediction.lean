module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Positivity

/-! A common test norm for the stationary posterior. An exponential
estimate may lose spatial weights between the input and the output.
Store the mean and the entire centered orbit in the output norm.
Only orbits of actual tests are used, so the shift still acts by
conditional prediction on every test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open Reference BoundedContinuousFunction
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {B : Tests A E} {q : Letters A}

/-- The input norm controls the prediction in a possibly weaker
spatial norm. The predictor need only act algebraically on the core. -/
structure Prediction (Q : Sample B q) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  step : E →ₗ[ℝ] E
  one : step B.one = B.one
  mean : ∀ f, Q.law (step f) = Q.law f
  view : E →ₗ[ℝ] H
  r : ℝ
  pos : 0 < r
  lt : r < 1
  C : ℝ
  nonneg : 0 ≤ C
  decay : ∀ f n, ‖view ((step ^ n) f - Q.law f • B.one)‖ ≤ r^n * (C * ‖f‖)

namespace Prediction

variable {Q : Sample B q} (P : Prediction Q H)

abbrev Track (H : Type*) [NormedAddCommGroup H] := ℝ × (ℕ →ᵇ H)

def entry (n : ℕ) : E →ₗ[ℝ] H :=
  (P.r^n)⁻¹ • P.view.comp (P.step^n - Q.law.toLinearMap.smulRight B.one)

theorem entry_le (f : E) (n : ℕ) : ‖P.entry n f‖ ≤ P.C * ‖f‖ := by
  change ‖(P.r^n)⁻¹ • P.view ((P.step^n) f - Q.law f • B.one)‖ ≤ _
  rw [norm_smul_of_nonneg (inv_nonneg.mpr (pow_nonneg P.pos.le _))]
  exact (inv_mul_le_iff₀ (pow_pos P.pos n)).mpr (P.decay f n)

def sequence : E →L[ℝ] (ℕ →ᵇ H) :=
  let D : E →ₗ[ℝ] (ℕ →ᵇ H) :=
    { toFun := fun f => ofNormedAddCommGroupDiscrete (fun n => P.entry n f)
        (P.C * ‖f‖) (P.entry_le f)
      map_add' := by
        intro f g
        ext n
        exact map_add (P.entry n) f g
      map_smul' := by
        intro c f
        ext n
        exact map_smul (P.entry n) c f }
  D.mkContinuous P.C fun f => (BoundedContinuousFunction.norm_le
    (mul_nonneg P.nonneg (norm_nonneg f))).mpr (P.entry_le f)

def track : E →L[ℝ] Track H := Q.law.prod P.sequence

abbrev Test := ↥P.track.range

def lift : E →L[ℝ] P.Test := P.track.rangeRestrict

theorem surjective : Function.Surjective P.lift := by
  rintro ⟨_,f,rfl⟩
  exact ⟨f,rfl⟩

def average : P.Test →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℕ →ᵇ H)).comp P.track.range.subtypeL

theorem average_lift (f : E) : P.average (P.lift f) = Q.law f := rfl

/-- Recover the uncentered test in the weaker spatial norm. -/
def read : P.Test →L[ℝ] H :=
  ((BoundedContinuousFunction.evalCLM ℝ (0 : ℕ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℕ →ᵇ H)).comp P.track.range.subtypeL)) +
      P.average.smulRight (P.view B.one)

theorem read_lift (f : E) : P.read (P.lift f) = P.view f := by
  change (P.r^0)⁻¹ • P.view ((P.step^0) f - Q.law f • B.one) +
    Q.law f • P.view B.one = _
  rw [pow_zero,pow_zero,inv_one,one_smul,map_sub,map_smul,sub_add_cancel]
  rfl

theorem entry_one (n : ℕ) : P.entry n B.one = 0 := by
  have h : (P.step^n) B.one = B.one := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,P.one,ih]
  change (P.r^n)⁻¹ • P.view ((P.step^n) B.one - Q.law B.one • B.one) = _
  rw [h,Q.law_one,one_smul,sub_self,map_zero,smul_zero]

theorem entry_step (n : ℕ) (f : E) : P.entry n (P.step f) = P.r • P.entry (n+1) f := by
  change (P.r^n)⁻¹ • P.view ((P.step^n) (P.step f) - Q.law (P.step f) • B.one) =
    P.r • ((P.r^(n+1))⁻¹ • P.view ((P.step^(n+1)) f - Q.law f • B.one))
  rw [P.mean,pow_succ,pow_succ,mul_apply_eq_comp,smul_smul,mul_inv_rev,
    mul_inv_cancel_left₀ P.pos.ne']

def shift : Track H →L[ℝ] Track H :=
  (ContinuousLinearMap.fst ℝ ℝ (ℕ →ᵇ H)).prod
    (P.r • ((compContinuousCLM H ℝ ⟨Nat.succ,continuous_of_discreteTopology⟩).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℕ →ᵇ H))))

theorem shift_track (f : E) : P.shift (P.track f) = P.track (P.step f) := by
  refine Prod.ext (P.mean f).symm ?_
  ext n
  exact (P.entry_step n f).symm

def predict : P.Test →L[ℝ] P.Test :=
  (P.shift.comp P.track.range.subtypeL).codRestrict P.track.range (by
    intro x
    obtain ⟨f,rfl⟩ := P.surjective x
    exact ⟨P.step f,(P.shift_track f).symm⟩)

theorem predict_lift (f : E) : P.predict (P.lift f) = P.lift (P.step f) :=
  Subtype.ext (P.shift_track f)

theorem centered (x : P.Test) :
    ‖P.predict x - P.average (P.predict x) • P.lift B.one‖ ≤ P.r * ‖x‖ := by
  change ‖P.shift x.val - (P.shift x.val).1 • P.track B.one‖ ≤ _
  have h := mul_nonneg P.pos.le (norm_nonneg x)
  rw [Prod.norm_def]
  refine max_le ?_ ((BoundedContinuousFunction.norm_le h).mpr fun n => ?_)
  · change ‖x.val.1 - x.val.1 * Q.law B.one‖ ≤ _
    rw [Q.law_one,mul_one,sub_self,norm_zero]
    exact h
  change ‖P.r • x.val.2 (n+1) - x.val.1 • P.entry n B.one‖ ≤ _
  rw [P.entry_one,smul_zero,sub_zero,norm_smul_of_nonneg P.pos.le]
  refine mul_le_mul_of_nonneg_left ((x.val.2.norm_coe_le_norm _).trans ?_) P.pos.le
  change ‖x.val.2‖ ≤ ‖x.val‖
  rw [Prod.norm_def]
  exact le_max_right _ _

def transpose {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F →L[ℝ] F) :
    (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ F F ℝ).flip L

/-- The transpose is taken on the entire normed dual. The estimate
only applies after removing the mass of a signed reading. -/
def posterior : (P.Test →L[ℝ] ℝ) →L[ℝ] P.Test →L[ℝ] ℝ :=
  transpose P.predict

theorem posterior_lift (d : P.Test →L[ℝ] ℝ) (f : E) :
    P.posterior d (P.lift f) = d (P.lift (P.step f)) := congrArg d (P.predict_lift f)

theorem preserve (d : P.Test →L[ℝ] ℝ) :
    P.posterior d (P.lift B.one) = d (P.lift B.one) := by rw [P.posterior_lift,P.one]

theorem contraction :
    ‖P.posterior.comp (Coupling.remove
      (ContinuousLinearMap.apply ℝ ℝ (P.lift B.one)) P.average)‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ P.pos.le fun d =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg P.pos.le (norm_nonneg d)) fun x => ?_) P.lt
  change ‖d (P.predict x) - d (P.lift B.one) * P.average (P.predict x)‖ ≤ _
  rw [mul_comm (d (P.lift B.one)),← smul_eq_mul,← map_smul,← map_sub]
  refine (d.le_opNorm_of_le (P.centered x)).trans_eq ?_
  rw [← mul_assoc,mul_comm ‖d‖]

end Prediction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
