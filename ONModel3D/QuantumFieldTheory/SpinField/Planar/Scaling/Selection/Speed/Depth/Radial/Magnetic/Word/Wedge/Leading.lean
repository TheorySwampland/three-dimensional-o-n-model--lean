module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the surviving real mode and its residual on the same physical wall. The incoming magnetic scale cancels exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Filter Real Expense TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (thickness)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {ν : State} {L r d j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ : ℝ}

def price (M N W C : ℝ) (k : ℕ) :=
  let A := ((k:ℝ)+1)*M*N*(C*32)
  let B := 2*W*(C*32)
  2*(A*B+(B+A)*A)

theorem real_terms {x y E K F G : ℝ}
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (he : E ≤ F*y*x) (hk : K ≤ G*x) :
    2*(E*K+(K+E)*E) ≤ 2*(F*G+(G+F)*F)*y*x^2 := by
  have hf : E ≤ F*x := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hF hy') hx)
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul he hk hK (by positivity))
      (mul_le_mul (add_le_add hk hf) he hE (by positivity))) zero_le_two).trans_eq ?_
  ring

set_option maxHeartbeats 700000 in
theorem leading (a : Growth ν α C) (h : Position m j d p)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hW : 0 ≤ W) (hk : n ≤ k)
    (hθ : 0 < θ) (hs : 32*exp (θ*j)*r ≤ d) (he : 8*ε ≤ α*θ) (L : ℕ) :
    let χ := 2 * (W * leg ν (height L d) / leg ν (r*width L))
    let X := exp (2*ε*j)*leg ν (r*width L)/leg ν L
    let E := (n+1:ℝ)*(M*N*Single.price ν α (r*width L) (height L d)*X)
    2*(E*(χ*X)+(χ*X+E)*E) ≤
      price M N W C k * exp (-(α*θ/2)*j) * unit ν L d^2 := by
  intro χ X E
  let v := leg ν (height L d) / leg ν L
  let q := Single.gain α (r*width L) (height L d)
  let x := exp (2*ε*j)*unit ν L d
  let y := exp (-(α*θ)*j)
  have h₁ := leg_pos a.free (r*width L)
  have h₂ := leg_pos a.free (height L d)
  have h₃ := leg_pos a.free L
  have hC := a.constant_pos
  have hα := a.pos
  have hx : 0 ≤ x := mul_nonneg (exp_pos _).le (unit_pos a L d).le
  have hy : 0 ≤ y := (exp_pos _).le
  have hy' : y ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hα.le hθ.le)) (Nat.cast_nonneg _))
  have hq : 0 ≤ q := by unfold q Single.gain; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hu : 0 < unit ν L d := unit_pos a L d
  have hχ : χ*X = 2*W*v*exp (2*ε*j) := by
    unfold χ X v
    field_simp
  have hE : E = ((n:ℝ)+1)*M*N*v*q*exp (2*ε*j) := by
    unfold E X Single.price v q
    field_simp
  have hb : χ*X ≤ 2*W*(C*32)*x := by
    rw [hχ]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (unit_height a h L) (by positivity : 0 ≤ 2*W))
        (exp_pos _).le).trans_eq ?_
    unfold x
    ring
  have ha : E ≤ ((k:ℝ)+1)*M*N*(C*32)*y*x := by
    rw [hE]
    have hn : (n:ℝ)+1 ≤ (k:ℝ)+1 := add_le_add (Nat.cast_le.mpr hk) le_rfl
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hM) hN
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hh (unit_height a h L) hv (by positivity))
        (gain hα h L hs) hq (by positivity)) (exp_pos _).le).trans_eq ?_
    unfold x y
    ring
  refine (real_terms (by rw [hE]; positivity) (by rw [hχ]; positivity)
    (by positivity) (by positivity) hx hy hy' ha hb).trans ?_
  have hp : 0 ≤ price M N W C k := by unfold price; dsimp only; positivity
  have hg : y * exp (2*ε*j)^2 ≤ exp (-(α*θ/2)*j) := by
    unfold y
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) j)]
  unfold x
  rw [mul_pow,← mul_assoc, mul_assoc (2*_)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hp) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
