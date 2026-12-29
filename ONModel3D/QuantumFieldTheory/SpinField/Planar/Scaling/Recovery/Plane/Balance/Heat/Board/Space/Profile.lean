module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Quad
import Mathlib.Tactic.Ring

/-! Spatial prices for four independent flat sections. Two cuts of a
full circle and four sealed strips have the same multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix Real
open Scaling.Equator.Loop.Time.Light.Slab
open scoped MatrixOrder Matrix.Norms.L2Operator Classical

set_option synthInstance.maxSize 2048

structure Price (n : ℕ) (T w m u v : ℕ+) (z y C r s ε : ℝ) : Prop where
  quarter : ∃ q : ℕ, u.val = 4*q ∧ v.val = 2*q
  step : (m.val : ℝ) ≤ v.val*s
  cost : log y + 4*(v.val:ℝ)*log ‖Flat.layer n T w‖ - log z ≤ 2*(C*r)
  moment : log (Flat.Z n m T w) - m.val*log ‖Flat.layer n T w‖ ≤ ε*r/4

variable {J : Type} [Fintype J] [DecidableEq J]

def Profile (n : ℕ) (T w : ℕ+) (S : Matrix J J ℝ) : Prop :=
  S.PosSemidef ∧ ‖S‖ ≤ ‖Flat.layer n T w‖^4 ∧
    ∀ m : ℕ+, (S ^ m.val).trace = Flat.Z n m T w ^ 4

theorem strip_profile (n : ℕ) (T w : ℕ+) :
    Profile n T (2*w) (twins (twins (strip n T w))) := by
  obtain ⟨hp,hn,ht⟩ := strip_data n T w
  refine ⟨twins_pos (twins_pos hp),?_,fun m => ?_⟩
  · have h := twins_norm (twins_norm hn.le)
    rwa [← pow_mul] at h
  · rw [twins_trace,twins_trace,ht,← pow_mul]

theorem circle_profile (n : ℕ) (T d a : ℕ+) :
    Profile n T (2*d+2*a) (twins (circle n T d a)) := by
  obtain ⟨hp,hn,ht⟩ := circle_data n T d a
  refine ⟨twins_pos hp,?_,fun m => ?_⟩
  · have h := twins_norm hn
    rwa [← pow_mul] at h
  · rw [twins_trace,ht,← pow_mul]

variable {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} {T w m u v : ℕ+} {z y C r s ε : ℝ}
    {P Q : Matrix (I × I) (I × I) ℝ} {S : Matrix J J ℝ}

theorem Price.modes (p : Price n T w m u v z y C r s ε)
    (hs : 0 < s) (hz : 0 < z) (hy : 0 < y) (hS : Profile n T w S)
    (A : J → Matrix I I ℝ) (hP : P = Board.sew A (S^u.val))
    (hQ : Q = Board.sew A (S^v.val)) (hq : 0 ≤ Q ∧ Q.trace = y) :
    Heat.Modes (z⁻¹ • P) C r s ε := by
  obtain ⟨q,hu,hv⟩ := p.quarter
  exact log_modes A hS.1 hS.2.1 (hS.2.2 m) (Flat.layer_norm_pos n T w)
    (Flat.Z_pos n m T w) hz hy hu hv hs p.step hP hQ hq.1 hq.2 p.cost p.moment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
