module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair

/-! Row-dependent powers and the operator inequalities they satisfy
pass to the completed Hilbert ultraproduct of the whole plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Filter MeasureTheory
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Whole family wholePower)
open Scaling.Equator.Loop.Time.Light.Energy (contract_pow)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (U : Ultrafilter ℕ)
  (X : Whole ν →L[ℂ] Whole ν) (hx : ‖X‖ ≤ 1)

def raiseTo (p : ℕ → ℕ) : Ultra.Space U (family ν) →L[ℂ] Ultra.Space U (family ν) :=
  Ultra.operator U (wholePower X hx p)

theorem raiseTo_norm (p : ℕ → ℕ) : ‖raiseTo U X hx p‖ ≤ 1 :=
  Ultra.norm_operator U zero_le_one (.of_forall fun i => contract_pow hx (p i))

theorem raiseTo_zero : raiseTo U X hx 0 = 1 :=
  Ultra.operator_one U (.of_forall fun _ => pow_zero X)

theorem raiseTo_add (p q : ℕ → ℕ) :
    raiseTo U X hx (p+q) = raiseTo U X hx p * raiseTo U X hx q :=
  Ultra.operator_mul U (.of_forall fun i => pow_add X (p i) (q i))

theorem raiseTo_mul (p : ℕ → ℕ) (a : ℕ) :
    raiseTo U X hx (a • p) = (raiseTo U X hx p)^a := by
  induction a with
  | zero => rw [zero_nsmul,raiseTo_zero,pow_zero]
  | succ a ih => rw [succ_nsmul,raiseTo_add,ih,pow_succ]

private theorem difference_power_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : E →L[ℂ] E) (hs : ‖S‖ ≤ 1) (m : ℕ) :
    ‖(1-S)^m‖ ≤ (2:ℝ)^m := by
  have h₁ : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
    simpa only [pow_zero] using contract_pow hs 0
  have h₂ : ‖1-S‖ ≤ 2 :=
    (norm_sub_le (1 : E →L[ℂ] E) S).trans ((add_le_add h₁ hs).trans_eq one_add_one_eq_two)
  induction m with
  | zero => simpa only [pow_zero] using h₁
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le ((1-S)^m) (1-S)).trans
      (mul_le_mul ih h₂ (norm_nonneg _) (pow_nonneg (by norm_num) _))

private def differenceRows (p : ℕ → ℕ) (m : ℕ) : Ultra.operators (family ν) :=
  ⟨fun i => (1-X^(p i))^m,2^m,fun i =>
    difference_power_norm (X^(p i)) (contract_pow hx (p i)) m⟩

private theorem operator_difference_one (p : ℕ → ℕ) :
    Ultra.operator U (differenceRows X hx p 1) = 1-raiseTo U X hx p := by
  apply Ultra.operator_ext U
  intro x
  change Ultra.operator U (differenceRows X hx p 1) (Ultra.vector U x) =
    Ultra.vector U x - Ultra.operator U (wholePower X hx p) (Ultra.vector U x)
  rw [Ultra.operator_vector,Ultra.operator_vector,← map_sub]
  apply Ultra.vector_eq
  exact .of_forall fun i => by simp [differenceRows,wholePower]

private theorem operator_difference_pow (p : ℕ → ℕ) (m : ℕ) :
    Ultra.operator U (differenceRows X hx p m) = (1-raiseTo U X hx p)^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact Ultra.operator_one U (.of_forall fun i => pow_zero (1-X^(p i)))
  | succ m ih =>
    rw [Ultra.operator_mul U (A := differenceRows X hx p m) (B := differenceRows X hx p 1)
      (.of_forall fun i => by simp [differenceRows,pow_succ]),ih,
      operator_difference_one,pow_succ]

theorem raiseTo_difference (Y : Whole ν →L[ℂ] Whole ν) (hy : ‖Y‖ ≤ 1)
    (p q : ℕ → ℕ) (m : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in U, ‖(1-X^(p i))^m * Y^(q i)‖ ≤ C) :
    ‖(1-raiseTo U X hx p)^m * raiseTo U Y hy q‖ ≤ C := by
  let A := differenceRows X hx p m
  let B := wholePower Y hy q
  let D : Ultra.operators (family ν) := ⟨fun i => A.val i * B.val i,by
    obtain ⟨a,ha⟩ := A.property
    obtain ⟨b,hb⟩ := B.property
    exact ⟨a*b,fun i => (norm_mul_le _ _).trans
      (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))⟩⟩
  have he : Ultra.operator U D = Ultra.operator U A * Ultra.operator U B :=
    Ultra.operator_mul U (.of_forall fun _ => rfl)
  have hb := Ultra.norm_operator U (A := D) hc h
  rwa [he,operator_difference_pow] at hb

theorem raiseTo_commute (Y : Whole ν →L[ℂ] Whole ν) (hy : ‖Y‖ ≤ 1) (p q : ℕ → ℕ)
    (hxy : Commute X Y) : Commute (raiseTo U X hx p) (raiseTo U Y hy q) :=
  Ultra.operator_commute U (.of_forall fun i => (hxy.pow_left (p i)).pow_right (q i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
