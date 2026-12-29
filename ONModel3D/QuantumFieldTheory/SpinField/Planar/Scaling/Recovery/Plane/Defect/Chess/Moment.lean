module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Chess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Power.Normalize
import Mathlib.Tactic.Ring

/-! One common defect mark supplies both trace moments in the doubling estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Chess

open Matrix
open Scaling.Equator.Loop.Time.Light.Slab.Chess (SpinRow Box Mark origin square period)
open Balance.Heat.Board.Space (flat flat_data)
open scoped Matrix.Norms.L2Operator

theorem moment (n j k : ℕ) (S : ℕ+) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f : Box (SpinRow n S × SpinRow n S) k k → ℂ)
    (hmark : (double n S).total (origin (2*2^j) (2*2^j) f) = (x : ℂ))
    (hsmall : (double n S).total (square f) = (y : ℂ)) :
    let m := 2*2^j
    let N := period m k
    x^(4*m^2) ≤ ((flat n N N)^S.val).trace^(8*(m^2-1)) * y^(m^2) := by
  let r := (2 : ℕ)^j
  let m := 2*r
  let N := period m k
  let z := ((flat n N N)^S.val).trace
  have h := (double n S).mark_bound j f
  change ‖(double n S).total (origin m m f)‖^(m*m) ≤
    ‖(double n S).total (square f)‖^(r*r) *
      ‖(double n S).total (1 : Mark (SpinRow n S × SpinRow n S) k k m m)‖^(m*m-1) at h
  rw [hmark,hsmall,double_total_one n S k k m m] at h
  change ‖(x : ℂ)‖^(m*m) ≤ ‖(y : ℂ)‖^(r*r) * ‖((z^2 : ℝ) : ℂ)‖^(m*m-1) at h
  rw [Complex.norm_of_nonneg hx,Complex.norm_of_nonneg hy,Complex.norm_of_nonneg (sq_nonneg z)] at h
  have h' := pow_le_pow_left₀ (pow_nonneg hx _) h 4
  simp only [mul_pow,← pow_mul] at h'
  have hxpow : m*m*4 = 4*m^2 := by ring
  have hypow : r*r*4 = m^2 := by dsimp only [m]; ring
  have hzpow : 2*(m*m-1)*4 = 8*(m^2-1) := by rw [pow_two]; ring
  rw [hxpow,hypow,hzpow] at h'
  exact h'.trans_eq (mul_comm _ _)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The same mark realizes a positive-time moment on the large and small torus. -/
def Marks (n j k : ℕ) (t : ℕ+) (B : Matrix I I ℝ) (C : Matrix J J ℝ) : Prop :=
  ∀ a : ℕ+, ∃ f : Box (SpinRow n (a*t) × SpinRow n (a*t)) k k → ℂ,
    (double n (a*t)).total (origin (2*2^j) (2*2^j) f) = (↑((B^a.val).trace) : ℂ) ∧
    (double n (a*t)).total (square f) = (↑((C^a.val).trace) : ℂ)

theorem trace_bound {n j k : ℕ} {t : ℕ+} {B : Matrix I I ℝ} {C : Matrix J J ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hmarks : Marks n j k t B C) :
    let m := 2*2^j
    let N := period m k
    let K := flat n N N
    ∀ a : ℕ, 0 < a →
      (B^a).trace^(4*m^2) ≤ (K^(a*t.val)).trace^(8*(m^2-1)) * (C^a).trace^(m^2) := by
  dsimp only
  intro a ha
  let a' : ℕ+ := ⟨a,ha⟩
  obtain ⟨f,hmark,hsmall⟩ := hmarks a'
  exact moment n j k (a'*t) (hB.pow a).trace_nonneg (hC.pow a).trace_nonneg f hmark hsmall

theorem norm_bound {n j k : ℕ} {t : ℕ+} {B : Matrix I I ℝ} {C : Matrix J J ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hmarks : Marks n j k t B C) :
    let m := 2*2^j
    let N := period m k
    let K := flat n N N
    ‖B‖^(4*m^2) ≤ ‖K‖^(8*t.val*(m^2-1)) * C.trace^(m^2) := by
  let m := 2*2^j
  let N := period m k
  exact Defect.power_bound (flat n N N) B C (flat_data n N N).1 hB hC t.val m (trace_bound hB hC hmarks)

theorem normalized_bound {n j k : ℕ} {t : ℕ+} {B : Matrix I I ℝ} {C : Matrix J J ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hmarks : Marks n j k t B C) {p : ℝ}
    (hpressure : let m := 2*2^j; let N := period m k; Real.exp (p * (m : ℝ)^2) ≤ ‖flat n N N‖) :
    let m := 2*2^j
    let N := period m k
    (‖B‖ / ‖flat n N N‖^(2*t.val))^4 ≤ C.trace / Real.exp (8*(t.val : ℝ)*p) := by
  let m := 2*2^j
  let N := period m k
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  exact Defect.normalized_bound (flat n N N) B C (flat_data n N N).1 hB hC t.val m hm
    (trace_bound hB hC hmarks) hpressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Chess
end
