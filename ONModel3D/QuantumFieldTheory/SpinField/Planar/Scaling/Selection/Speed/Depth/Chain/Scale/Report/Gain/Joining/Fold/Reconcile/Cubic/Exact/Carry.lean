module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Evaluation

/-! Push free multisets by the actual motion, multiplying by one sign for
each occurrence. A closed word then reads the pullback at exactly the same jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Finset Network.Diagram WordJet PowerSeries
open Recovery.Letter.Restart.Symmetry (Group3)
open Cut (Atom)
open Cut.Free (functional functional_single token)
open scoped Classical

abbrev AlgebraAt (s : Shape) := Cut.Free.Space Direction (Atom s)
abbrev ReadingAt (s : Shape) := Multiset (Atom s) → Direction

variable {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    (p : Motion a x y)

def pull (g : ReadingAt s') : ReadingAt s :=
  fun w => C (factor a x w) * g (w.map p.atom)

def monomials : Multiplicative (Multiset (Atom s)) →* AlgebraAt s' where
  toFun w := AddMonoidAlgebra.single (w.toAdd.map p.atom) (C (factor a x w.toAdd))
  map_one' := by
    change AddMonoidAlgebra.single ((0 : Multiset (Atom s)).map p.atom)
      (C (factor a x 0)) = (1 : AlgebraAt s')
    rw [factor,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,map_one]
    rfl
  map_mul' w v := by
    change AddMonoidAlgebra.single ((w.toAdd + v.toAdd).map p.atom)
      (C (factor a x (w.toAdd + v.toAdd))) = _
    rw [factor_add,map_mul,Multiset.map_add,AddMonoidAlgebra.single_mul_single]

def carry : AlgebraAt s →ₐ[Direction] AlgebraAt s' :=
  AddMonoidAlgebra.lift Direction (AlgebraAt s') (Multiset (Atom s)) (monomials p)

theorem carry_word (w : Multiset (Atom s)) :
    carry p (AddMonoidAlgebra.single w 1) =
      C (factor a x w) • (AddMonoidAlgebra.single (w.map p.atom) 1 : AlgebraAt s') := by
  rw [carry,AddMonoidAlgebra.lift_single,one_smul,AddMonoidAlgebra.smul_single',mul_one]
  rfl

theorem carry_token (u : Atom s) :
    carry p (token Direction u) = C (a.2.sign (Geometry.color x u)) • token Direction (p.atom u) := by
  rw [token,carry_word,factor,Multiset.map_singleton,Multiset.prod_singleton,Multiset.map_singleton]
  rfl

theorem pair (g : ReadingAt s') (u : AlgebraAt s) :
    functional (pull p g) u = functional g (carry p u) := by
  induction u using AddMonoidAlgebra.induction_on with
  | of w =>
    change functional (pull p g) (AddMonoidAlgebra.single w 1) =
      functional g (carry p (AddMonoidAlgebra.single w 1))
    rw [functional_single,one_mul,carry_word,map_smul,functional_single,one_mul,smul_eq_mul]
    rfl
  | add _ _ hu hv => rw [map_add,map_add,map_add,hu,hv]
  | smul _ _ hu => rw [map_smul,map_smul,map_smul,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
