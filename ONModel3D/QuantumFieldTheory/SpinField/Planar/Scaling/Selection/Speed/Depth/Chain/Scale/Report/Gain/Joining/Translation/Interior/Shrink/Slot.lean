module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Point

/-! An ordinary measurement on the ordered tuple is a tested observation in any one replaced letter. It suffices to identify that slot on priced point masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space Carrier unit tensor joined stacked)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (stack measurable_stack)
open Letter.Period.Magnetic.Initial.Place (stack_mem)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u v r : ℝ} {V Y X : Finset Site}
    {w : Flow.Family} {χ : Wide}

set_option maxHeartbeats 800000

open Function (update_self update_of_ne)
open Acceleration.Support (point)
open Letter.Period.Magnetic.Initial (Tested)

variable {x : ∀ i : ↥V, Space G v r {i.val}}
    {y : ∀ i : ↥V, ℝ → Space G v r {i.val}}
    {R : ℝ → Table.Map (Frozen G v r V)}

def anchors (G : Frame κ) (v r : ℝ) (V : Finset Site) : Frozen G v r V :=
  fun i => unit G v r {(V.equivFin.symm i).val}

local notation "basis₀" => anchors G v r V

theorem frozen_update (k : Fin V.card) (b : Space G v r {(V.equivFin.symm k).val}) :
    frozen (Function.update x (V.equivFin.symm k) b) =
      tensor basis₀ (Function.update (fun i => x (V.equivFin.symm i)) k b) := by
  refine congrArg (tensor basis₀) (funext fun i => ?_)
  by_cases h : i = k
  · subst i
    rw [update_self,update_self]
  rw [update_of_ne h,update_of_ne (V.equivFin.symm.injective.ne h)]

theorem frozen_tested (T : Table.Map (Frozen G v r V)) (i : ↥V) :
    Tested (fun b => N.eval _ (frozen (Function.update x i b)) T) := by
  obtain ⟨k,rfl⟩ := V.equivFin.symm.surjective i
  simp only [frozen_update]
  exact Turn.tested_tensor (A := fun i : Fin V.card => Fiber G v r {(V.equivFin.symm i).val})
    basis₀ (fun i => x (V.equivFin.symm i)) k T

theorem slot_pair (χ : Wide) (T : Table.Map (Frozen G v r V)) (i : ↥V)
    (U : Table.Map (Fiber G v r {i.val}))
    (he : ∀ w, N.eval _ (frozen (Function.update x i (point χ w))) T =
      Slot.price G χ.val w.val * U w) (b : Space G v r {i.val}) :
    N.eval _ (frozen (Function.update x i b)) T = N.eval _ b U := by
  refine congrFun (Shield.Final.Frozen.point_ext χ (frozen_tested (x := x) T i)
    (show Tested (fun b => N.eval _ b U) from ⟨U,fun _ => rfl⟩) ?_) b
  intro w
  rw [he,point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
