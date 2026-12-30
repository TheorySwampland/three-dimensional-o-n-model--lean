module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Lift

/-! Time and spatial powers on an arbitrary family of Hilbert
spaces. A uniform norm bound passes to the completed ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray

open Filter Equator.Loop.Time.Light
open Energy (contract_pow)
open Recovery.Plane.Cone.Ray (difference_power_norm)

variable {F : ℕ → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (U : Ultrafilter ℕ) (X : ∀ i, F i →L[ℂ] F i) (hx : ∀ i, ‖X i‖ ≤ 1)

def powers (p : ℕ → ℕ) : Ultra.operators F :=
  ⟨fun i => X i ^ p i,1,fun i => contract_pow (hx i) (p i)⟩

def raiseTo (p : ℕ → ℕ) : Ultra.Space U F →L[ℂ] Ultra.Space U F :=
  Ultra.operator U (powers X hx p)

theorem raiseTo_norm (p : ℕ → ℕ) : ‖raiseTo U X hx p‖ ≤ 1 :=
  Ultra.norm_operator U zero_le_one (.of_forall fun i => contract_pow (hx i) (p i))

theorem raiseTo_zero : raiseTo U X hx 0 = 1 :=
  Ultra.operator_one U (.of_forall fun i => pow_zero (X i))

theorem raiseTo_add (p q : ℕ → ℕ) :
    raiseTo U X hx (p+q) = raiseTo U X hx p * raiseTo U X hx q :=
  Ultra.operator_mul U (.of_forall fun i => pow_add (X i) (p i) (q i))

theorem raiseTo_mul (p : ℕ → ℕ) (a : ℕ) :
    raiseTo U X hx (a • p) = (raiseTo U X hx p)^a := by
  induction a with
  | zero => rw [zero_nsmul,raiseTo_zero,pow_zero]
  | succ a ih => rw [succ_nsmul,raiseTo_add,ih,pow_succ]

private def differenceRows (p : ℕ → ℕ) (m : ℕ) : Ultra.operators F :=
  ⟨fun i => (1-X i^(p i))^m,2^m,fun i =>
    difference_power_norm (X i^(p i)) (contract_pow (hx i) (p i)) m⟩

private theorem operator_difference_one (p : ℕ → ℕ) :
    Ultra.operator U (differenceRows X hx p 1) = 1-raiseTo U X hx p := by
  apply Ultra.operator_ext U
  intro x
  change Ultra.operator U (differenceRows X hx p 1) (Ultra.vector U x) =
    Ultra.vector U x - Ultra.operator U (powers X hx p) (Ultra.vector U x)
  rw [Ultra.operator_vector,Ultra.operator_vector,← map_sub]
  apply Ultra.vector_eq
  exact .of_forall fun i => by simp [differenceRows,powers]

private theorem operator_difference_pow (p : ℕ → ℕ) (m : ℕ) :
    Ultra.operator U (differenceRows X hx p m) = (1-raiseTo U X hx p)^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact Ultra.operator_one U (.of_forall fun i => pow_zero (1-X i^(p i)))
  | succ m ih =>
    rw [Ultra.operator_mul U (A := differenceRows X hx p m) (B := differenceRows X hx p 1)
      (.of_forall fun i => by simp [differenceRows,pow_succ]),ih,
      operator_difference_one,pow_succ]

theorem raiseTo_difference (Y : ∀ i, F i →L[ℂ] F i) (hy : ∀ i, ‖Y i‖ ≤ 1)
    (p q : ℕ → ℕ) (m : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in U, ‖(1-X i^(p i))^m * Y i^(q i)‖ ≤ C) :
    ‖(1-raiseTo U X hx p)^m * raiseTo U Y hy q‖ ≤ C := by
  let A := differenceRows X hx p m
  let B := powers Y hy q
  let D : Ultra.operators F := ⟨fun i => A.val i * B.val i,by
    obtain ⟨a,ha⟩ := A.property
    obtain ⟨b,hb⟩ := B.property
    exact ⟨a*b,fun i => (norm_mul_le _ _).trans
      (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))⟩⟩
  have he : Ultra.operator U D = Ultra.operator U A * Ultra.operator U B :=
    Ultra.operator_mul U (.of_forall fun _ => rfl)
  have hb := Ultra.norm_operator U (A := D) hc h
  rwa [he,operator_difference_pow] at hb

theorem raiseTo_commute (Y : ∀ i, F i →L[ℂ] F i) (hy : ∀ i, ‖Y i‖ ≤ 1) (p q : ℕ → ℕ)
    (hxy : ∀ i, Commute (X i) (Y i)) : Commute (raiseTo U X hx p) (raiseTo U Y hy q) :=
  Ultra.operator_commute U (.of_forall fun i => ((hxy i).pow_left (p i)).pow_right (q i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray
end
