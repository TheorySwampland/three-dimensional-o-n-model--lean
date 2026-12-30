module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Price

/-! One thermal trace allowance controls the four-strip and full-circle profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

open Real
open scoped MatrixOrder
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board.Space (twins twins_pos twins_norm twins_trace log_modes)

set_option synthInstance.maxSize 2048

structure Price (n : ℕ) (T w m u v : ℕ+) (z y C r s ε : ℝ) : Prop where
  quarter : ∃ q : ℕ, u.val = 4*q ∧ v.val = 2*q
  step : (m.val : ℝ) ≤ v.val*s
  cost : log y + 4*(v.val:ℝ)*log ‖Strip.Flat.layer β n T w‖ - log z ≤ 2*(C*r)
  moment : log (Strip.Flat.Z β n m T w) - m.val*log ‖Strip.Flat.layer β n T w‖ ≤ ε*r/4

variable {J : Type} [Fintype J] [DecidableEq J]

def Profile (n : ℕ) (T w : ℕ+) (S : Matrix J J ℝ) : Prop :=
  S.PosSemidef ∧ ‖S‖ ≤ ‖Strip.Flat.layer β n T w‖^4 ∧
    ∀ m : ℕ+, (S ^ m.val).trace = Strip.Flat.Z β n m T w ^ 4

theorem strip_profile (n : ℕ) (T w : ℕ+) :
    Profile β n T (2*w) (twins (twins (strip β n T w))) := by
  obtain ⟨hp,hn,ht⟩ := strip_data β n T w
  refine ⟨twins_pos (twins_pos hp),?_,fun m => ?_⟩
  · have h := twins_norm (twins_norm hn.le)
    rwa [← pow_mul] at h
  · rw [twins_trace,twins_trace,ht,← pow_mul]

theorem circle_profile (n : ℕ) (T d a : ℕ+) :
    Profile β n T (2*d+2*a) (twins (circle β n T d a)) := by
  obtain ⟨hp,hn,ht⟩ := circle_data β n T d a
  refine ⟨twins_pos hp,?_,fun m => ?_⟩
  · have h := twins_norm hn
    rwa [← pow_mul] at h
  · rw [twins_trace,ht,← pow_mul]

variable {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} {T w m u v : ℕ+} {z y C r s ε : ℝ}
    {P Q : Matrix (I × I) (I × I) ℝ} {S : Matrix J J ℝ}

theorem Price.modes (p : Price β n T w m u v z y C r s ε)
    (hs : 0 < s) (hz : 0 < z) (hy : 0 < y) (hS : Profile β n T w S)
    (A : J → Matrix I I ℝ) (hP : P = sew A (S^u.val))
    (hQ : Q = sew A (S^v.val)) (hq : 0 ≤ Q ∧ Q.trace = y) :
    Heat.Modes (z⁻¹ • P) C r s ε := by
  obtain ⟨q,hu,hv⟩ := p.quarter
  exact log_modes A hS.1 hS.2.1 (hS.2.2 m) (Strip.Flat.layer_norm_pos β n T w)
    (Strip.Flat.Z_pos β n m T w) hz hy hu hv hs p.step hP hQ hq.1 hq.2 p.cost p.moment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space
end
