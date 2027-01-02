module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Trim

/-! The entire derivative of the recentered map appears on the right of the shifted column, including its identity summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Module Selection.Path Selection.Path.Series Selection.Path.Secant
open WordJet PowerSeries
open scoped Classical

variable {X I ι σ : Type} [Fintype ι] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Module.Basis I ℝ X) (v : Family σ X X) (s : σ)

theorem renewal_derivative :
    (Move.renewal v s).derivSeries = (Series.identity σ X X + derivative v) s := by
  funext n
  cases n with
  | zero =>
    ext1 z
    ext1 y
    rw [show z = fun _ => (0:X) from Subsingleton.elim ..]
    change origin (Move.renewal v s).derivSeries y = y + origin (v s).derivSeries y
    rw [origin_deriv,origin_deriv,Move.renewal,Pi.add_apply,FormalMultilinearSeries.add_apply,
      _root_.add_apply,FormalMultilinearSeries.id_apply_one]
    rfl
  | succ n =>
    have he : Move.renewal v s (n+1+1) = v s (n+1+1) := by
      rw [Move.renewal,Pi.add_apply,FormalMultilinearSeries.add_apply,
        FormalMultilinearSeries.id_apply_of_one_lt _ _ _ (by omega : 1 < n+1+1),zero_add,
        centered,ite_eq_right (Nat.succ_ne_zero _)]
    rw [derivative_eq he,Pi.add_apply,FormalMultilinearSeries.add_apply,
      Series.identity,constFormalMultilinearSeries_apply_succ,zero_add]
    rfl

theorem chain_value (P : Family σ X (X →L[ℝ] (ι → ℝ))) (n : ℕ) (x y : X) (a : ι) :
    (Move.transfer P v ⋄ (Series.identity σ X X + derivative v)) s n (fun _ => x) y a =
      ∑ i ∈ range (n+1), (P s).comp (Move.renewal v s) i (fun _ => x)
        ((Move.renewal v s).derivSeries (n-i) (fun _ => x) y) a := by
  rw [Series.chain,Series.diag,_root_.sum_apply,Finset.sum_apply,renewal_derivative]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
