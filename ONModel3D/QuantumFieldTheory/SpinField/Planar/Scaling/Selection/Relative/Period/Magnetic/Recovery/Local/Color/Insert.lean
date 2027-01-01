module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background


/-! Commute color transport through a jet product and through every moving insertion window in the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

open Network Network.Flow Finset Module
open Flow.Slot (Mass Room)
open Mark.Orbit (push permute polarity)
open Mark.Book (Remote)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide} {n : ℕ}
    {P : Probes n F q} {R : Family → Jet ℂ n}

open Flow.Slot (point)
open Mark.Orbit (turn changeItem pull)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout place stack)

variable {u : ℝ} {k : ℕ} (g : Signed (Fin 2))

def act (V : Values n (Mass F q)) : Values n (Mass F q) := fun i => push g (V i)

theorem multiply_act {f : (Fin k → Mass F q) → Mass F u}
    (hf : ∀ x, push g (f x) = f (fun i => push g (x i)))
    (W : Fin k → Values n (Mass F q)) :
    act g (multiply n f W) = multiply n f (fun j => act g (W j)) := by
  funext i
  simp only [act,multiply,map_sum,map_smul,hf]

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)

theorem product_act (L : Layout F q u k) (W : Fin k → Values n (Mass F q)) :
    act g (multiply n (L.product η hA hq) W) =
      multiply n (L.product η hA hq) (fun j => act g (W j)) :=
  multiply_act g (Full.push_product g L η hA hq) W

variable {S : Set (Point 2)} {a : Spacing} (H : Window F q u k S a)

theorem pushed_insert (x : Fin (k+1) → Mass F q) :
    push g (H.insert η hA hq x) = H.insert η hA hq (fun i => push g (x i)) := by
  refine N.ext fun t => ?_
  rw [Mark.Orbit.eval_push,Window.insert,Window.insert,map_smul,map_smul,
    _root_.smul_apply,_root_.smul_apply,Dominated.eval,Dominated.eval]
  exact congrArg (_ • ·) (MeasureTheory.integral_congr_ae (.of_forall fun y => by
    rw [← Full.push_product g _ η hA hq,Mark.Orbit.eval_push]))

variable {V : Values n (Mass F q)}
    (hv : act g V = V)
    (W : Fin k → Values n (Mass F q))

include hv in
theorem column_act :
    act g (H.column η hA hq V W) = H.column η hA hq V (fun i => act g (W i)) := by
  rw [Window.column,Window.column,multiply_act g (pushed_insert g η hA hq H)]
  refine congrArg _ (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => exact hv
  | succ i => rfl

include hv in
theorem total_fixed {v s : ℝ} (h : Margin F q v u s a) :
    act g (h.total η hA hq V) = h.total η hA hq V := by
  rw [Margin.total,column_act g η hA hq _ hv]
  exact congrArg _ (funext fun i => Fin.elim0 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
