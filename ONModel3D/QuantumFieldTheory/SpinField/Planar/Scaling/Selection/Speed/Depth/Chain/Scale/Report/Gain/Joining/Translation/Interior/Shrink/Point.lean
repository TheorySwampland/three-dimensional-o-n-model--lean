module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Slot

/-! Determine frozen readings by point values on any subset of slots, keeping the other point values fixed. -/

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

local notation "basis₀" => anchors G v r V

variable {f g : (∀ i : ↥V, Space G v r {i.val}) → ℝ}

def frozenOrder (z : ∀ i : ↥V, Fiber G v r {i.val}) : Frozen G v r V :=
  fun k => z (V.equivFin.symm k)

theorem frozen_point (χ : Wide) (z : ∀ i : ↥V, Fiber G v r {i.val}) :
    frozen (fun i => point χ (z i)) =
      (∏ i : ↥V, Slot.price G χ.val (z i).val) • N.dirac (frozenOrder z) := by
  refine Eq.trans ((tensor basis₀).map_smul_univ
    (fun i => Slot.price G χ.val (z (V.equivFin.symm i)).val)
    (fun i => N.dirac (z (V.equivFin.symm i)))) ?_
  rw [Acceleration.Support.tensor_dirac]
  exact congrArg (· • N.dirac (frozenOrder z)) (Fintype.prod_equiv V.equivFin.symm _ _ fun _ => rfl)

theorem frozen_value (χ : Wide) (z : ∀ i : ↥V, Fiber G v r {i.val})
    (T : Table.Map (Frozen G v r V)) :
    N.eval _ (frozen (fun i => point χ (z i))) T =
      frozenPrice χ (frozenOrder z) * T (frozenOrder z) := by
  rw [frozen_point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  exact congrArg (· * T (frozenOrder z)) (Fintype.prod_equiv V.equivFin.symm
    (fun k => Slot.price G χ.val (frozenOrder z k).val) (fun i => Slot.price G χ.val (z i).val)
    (fun _ => rfl)).symm

theorem frozen_on (χ : Wide) (S : Finset ↥V)
    (hf : ∀ x i, i ∈ S → Tested (fun b => f (Function.update x i b)))
    (hg : ∀ x i, i ∈ S → Tested (fun b => g (Function.update x i b)))
    (a : ∀ i : ↥V, Fiber G v r {i.val})
    (he : ∀ z : ∀ i : ↥V, Fiber G v r {i.val}, (∀ i, i ∉ S → z i = a i) →
      f (fun i => point χ (z i)) = g (fun i => point χ (z i)))
    (x : ∀ i : ↥V, Space G v r {i.val}) (hx : ∀ i, i ∉ S → x i = point χ (a i)) :
    f x = g x := by
  have hh (R : Finset ↥V) (hr : R ⊆ S)
      (b : ∀ i : ↥V, Fiber G v r {i.val}) (hb : ∀ i, i ∉ S → b i = a i)
      (y : ∀ i : ↥V, Space G v r {i.val}) (hy : ∀ i, i ∉ R → y i = point χ (b i)) :
      f y = g y := by
    induction R using Finset.induction_on generalizing b y with
    | empty =>
      rw [show y = fun i => point χ (b i) from funext fun i => hy i (notMem_empty _)]
      exact he b hb
    | @insert i R hi ih =>
      have hS := hr (mem_insert_self i R)
      have ht : (fun c => f (Function.update y i c)) = (fun c => g (Function.update y i c)) := by
        refine Shield.Final.Frozen.point_ext χ (hf y i hS) (hg y i hS) fun z =>
          ih (fun _ h => hr (mem_insert_of_mem h)) (Function.update b i z) ?_ _ ?_
        · intro j hj
          rw [update_of_ne (ne_of_mem_of_not_mem hS hj).symm,hb j hj]
        intro j hj
        by_cases hn : j = i
        · subst j
          rw [update_self,update_self]
        rw [update_of_ne hn,update_of_ne hn]
        exact hy j (by simp [hn,hj])
      simpa only [Function.update_eq_self] using congrFun ht (y i)
  exact hh S Subset.rfl a (fun _ _ => rfl) x hx

theorem frozen_ext (χ : Wide)
    (hf : ∀ x i, Tested (fun b => f (Function.update x i b)))
    (hg : ∀ x i, Tested (fun b => g (Function.update x i b)))
    (he : ∀ z : ∀ i : ↥V, Fiber G v r {i.val}, f (fun i => point χ (z i)) = g (fun i => point χ (z i))) :
    f = g :=
  funext fun x => frozen_on χ univ (fun y i _ => hf y i) (fun y i _ => hg y i)
    (fun i => unit G v r {i.val}) (fun z _ => he z) x (fun _ h => (h (mem_univ _)).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
