module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Fold

/-! Sum all angular Gram labels on one family of boundary edges.
A paired reverse edge converts the bonds on the second side into
the same one-sided interaction as on the first side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator

variable {X : Type} (d : Double X) (n : ℕ)

private theorem read (u v : d.SpinTable n) (x : X) :
    Layer.unfoldPair _ d.side d.rev d.flip d.involutive (u,v) x =
      if d.side x = false then u (d.origin x) else v (d.origin x) := by
  by_cases hx : d.side x = false
  · rw [ite_eq_left hx]
    exact (congrArg (Layer.unfoldPair _ d.side d.rev d.flip d.involutive (u,v))
      (d.origin_left hx).symm).trans (Layer.unfold_left _ _ _ _ _ _ _)
  · rw [ite_eq_right hx]
    have he : d.rev (d.origin x).val = x := by
      rw [d.origin_right (Bool.eq_true_of_not_eq_false hx),d.involutive]
    exact (congrArg (Layer.unfoldPair _ d.side d.rev d.flip d.involutive (u,v))
      he.symm).trans (Layer.unfold_right _ _ _ _ _ _ _)

private theorem split (u v : d.SpinTable n) (j : Fin 2) (x : X) :
    let s := Layer.unfoldPair _ d.side d.rev d.flip d.involutive (u,v)
    bond n (s x) (s (d.step j x)) =
      d.internal n j u x * d.internal n j v (d.reverseEdge j x) *
        (if d.side (d.step j x) ≠ d.side x then bond n (u (d.origin x)) (v (d.origin x))
          else 1) := by
  dsimp only
  have he (h : d.side (d.step j x) ≠ d.side x) : d.origin (d.step j x) = d.origin x := by
    rw [d.bridge j x h,d.origin_rev]
  rw [read,read,internal,internal]
  simp only [reverseEdge,Equiv.coe_fn_mk,d.reverse,d.flip,d.origin_rev]
  cases hx : d.side x <;> cases hy : d.side (d.step j x)
  · simp
  · simp [he (by simp [hx,hy])]
  · simp [he (by simp [hx,hy]),bond_comm n (v (d.origin x))]
  · simp [bond_comm n (v (d.origin x))]

variable [Fintype X]

theorem horizontal (u v : d.SpinTable n) (j : Fin 2) :
    let s := Layer.unfoldPair _ d.side d.rev d.flip d.involutive (u,v)
    (∏ x, bond n (s x) (s (d.step j x))) =
      (∏ x, d.internal n j u x) * (∏ x, d.internal n j v x) *
        Kernel.vertical betaChi (Angular.canonical n) (u ∘ d.bind j) (v ∘ d.bind j) := by
  dsimp only
  simp only [split,Finset.prod_mul_distrib,(d.reverseEdge j).prod_comp]
  rw [← Finset.prod_filter]
  exact congrArg (_ * ·) (Finset.prod_subtype (p := fun x => d.side (d.step j x) ≠ d.side x)
    _ (by simp) (fun x => bond n (u (d.origin x)) (v (d.origin x))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
