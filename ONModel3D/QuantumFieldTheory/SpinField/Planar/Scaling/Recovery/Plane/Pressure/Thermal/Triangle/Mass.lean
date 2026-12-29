module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Splice

/-! The trace mass of either reshaping of the open rectangle is bounded
by the square of the sewn partition and a flat transfer power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Frame

variable {C : Type} (m : ℕ+)

open Balance (reflected)
open scoped Matrix.Norms.L2Operator

variable [Fintype C] [DecidableEq C] (V : C → ℝ) (B E : C → C → ℝ)
    (hV : ∀ z, 0 ≤ V z) (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

include hV hE in
theorem width (p : ℕ+) (k : ℕ) (hp : p.val = 2*m.val+k)
    (l : I ≃ Pair (m+m) C) (r : J ≃ Pair p C) :
    Balance.Joint.mass (Matrix.of fun i j =>
      rect p (m+m) V B E (l i).1 (l i).2 (r j).1 (r j).2) ≤
      ‖reflected (stripe m V B E)‖^k * (board m V B)^2 := by
  obtain ⟨U,_,α,M,hF,hM⟩ := splice m V B E hV hE p k hp
  let F := Corner.blade m V B E
  let L := l.trans ((folded m).symm.prodCongr (folded m).symm)
  let R := r.trans (α.symm.prodCongr α.symm)
  have he : (Matrix.of fun i j => rect p (m+m) V B E (l i).1 (l i).2 (r j).1 (r j).2) =
      (Triangle.split (close F) (extend F M)).submatrix L R :=
    Matrix.ext fun i j => Fits.split m V B E hE p hF (l i).1 (l i).2 (r j).1 (r j).2
  have h := mass_split_extend_relabel F M (reflected (stripe m V B E)) k hM L R
  rw [he]
  exact h.trans_eq (congrArg (fun z => ‖reflected (stripe m V B E)‖^k * z^2)
    (Corner.norm_sq m V B E hV hE))

include hV hE in
theorem height (p : ℕ+) (k : ℕ) (hp : p.val = 2*m.val+k)
    (l : I ≃ Pair p C) (r : J ≃ Pair (m+m) C) :
    Balance.Joint.mass (Matrix.of fun i j =>
      rect (m+m) p V B E (l i).1 (l i).2 (r j).1 (r j).2) ≤
      ‖reflected (stripe m V B E)‖^k * (board m V B)^2 := by
  obtain ⟨U,_,α,M,hF,hM⟩ := splice m V B E hV hE p k hp
  let F := Corner.blade m V B E
  let L := l.trans (α.symm.prodCongr α.symm)
  let R := r.trans ((folded m).symm.prodCongr (folded m).symm)
  have he : (Matrix.of fun i j => rect (m+m) p V B E (l i).1 (l i).2 (r j).1 (r j).2) =
      (Triangle.split (close F) (extend F M)).transpose.submatrix L R :=
    Matrix.ext fun i j => (rect_swap ..).trans
      (Fits.split m V B E hE p hF (r j).1 (r j).2 (l i).1 (l i).2)
  have h := mass_split_extend_transpose_relabel F M (reflected (stripe m V B E)) k hM L R
  rw [he]
  exact h.trans_eq (congrArg (fun z => ‖reflected (stripe m V B E)‖^k * z^2)
    (Corner.norm_sq m V B E hV hE))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Frame
end
