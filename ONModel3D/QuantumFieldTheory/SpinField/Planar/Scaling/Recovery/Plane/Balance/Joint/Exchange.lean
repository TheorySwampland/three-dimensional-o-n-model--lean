module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Minimax
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Convex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Variational
import Mathlib.Tactic.Ring

/-! Exchange the paired state test and the joint weight using
the strict uniform conclusion of the minimax theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem exchange {X Y : Set (Matrix I I ℝ)} {a : ℝ}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hk : IsCompact X) (hl : IsCompact Y)
    (hc : Convex ℝ X) (hd : Convex ℝ Y)
    (hp : ∀ P ∈ X, 0 ≤ P) (hq : ∀ Q ∈ Y, 0 ≤ Q)
    (hb : ∀ P ∈ X, ∀ Q ∈ Y, fidelity P Q < a) :
    ∃ H : Matrix I I ℝ, H.PosDef ∧ ∀ P ∈ X, ∀ Q ∈ Y, value P Q H < a := by
  let f (x : Matrix I I ℝ × Matrix I I ℝ) (H : Matrix I I ℝ) := value x.1 x.2 H
  let D : Set (Matrix I I ℝ) := {H | H.PosDef}
  have hcont (H : Matrix I I ℝ) : Continuous (fun x => f x H) := by
    have ht : Continuous (Matrix.trace : Matrix I I ℝ → ℝ) := continuous_id.matrix_trace
    unfold f value
    exact ((ht.comp (continuous_fst.mul_const H)).add
      (ht.comp (continuous_snd.mul_const H⁻¹))).div_const 2
  have hconc (H : Matrix I I ℝ) : ConcaveOn ℝ (X ×ˢ Y) (fun x => f x H) := by
    refine ⟨hc.prod hd,?_⟩
    intro x _ y _ s t _ _ _
    change s * value x.1 x.2 H + t * value y.1 y.2 H ≤
      value (s • x.1 + t • y.1) (s • x.2 + t • y.2) H
    have he : value (s • x.1 + t • y.1) (s • x.2 + t • y.2) H =
        s * value x.1 x.2 H + t * value y.1 y.2 H := by
      simp only [value,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul]
      ring
    exact he.ge
  obtain ⟨H,hH,h⟩ := uniform_lt (f := f) (Y := D) (hx.prod hy) (hk.prod hl) (hc.prod hd)
    posDef_convex (fun H _ => (hcont H).continuousOn) (fun H _ => hconc H)
    (fun x _ => continuous_value x.1 x.2) (fun x hx' => convex_value x.1 (hq x.2 hx'.2))
    (fun x hx' => variational (hp x.1 hx'.1) (hq x.2 hx'.2) (hb x.1 hx'.1 x.2 hx'.2))
  exact ⟨H,hH,fun P hP Q hQ => h (P,Q) ⟨hP,hQ⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
