module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Unseen

/-! The remaining tensor keeps the original location of each unfixed index. Every slot outside the seen set still defines a tested reading. -/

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

variable {J : Finset ↥V}
    {x : ∀ i : ↥V, Space G v r {i.val}}

local notation "V₀" => unassigned V J

def unfilled (J : Finset ↥V) (x : ∀ i : ↥V, Space G v r {i.val}) :
    ∀ i : ↥(unassigned V J), Space G v r {i.val} := fun i => x (place V J i)

def rest (J : Finset ↥V) (z : ∀ i : ↥V, Fiber G v r {i.val}) :
    ∀ i : ↥(unassigned V J), Fiber G v r {i.val} := fun i => z (place V J i)

theorem unfilled_update (i : ↥V₀) (b : Space G v r {i.val}) :
    unfilled J (Function.update x (place V J i) b) = Function.update (unfilled J x) i b := by
  funext j
  by_cases h : j = i
  · subst j
    rw [update_self]
    exact update_self (place V J i) b x
  rw [update_of_ne h]
  exact update_of_ne ((place V J).injective.ne h) _ _

theorem rest_tested (T : Table.Map (Frozen G v r V₀)) (i : ↥V) (hi : i ∉ J) :
    Tested (fun b => N.eval _ (frozen (unfilled J (Function.update x i b))) T) := by
  obtain ⟨j,rfl⟩ := place_surjective i hi
  have he : (fun b => N.eval _ (frozen (unfilled J (Function.update x (place V J j) b))) T) =
      (fun b => N.eval _ (frozen (Function.update (unfilled J x) j b)) T) :=
    funext fun b => congrArg (fun v => N.eval _ (frozen v) T)
      (unfilled_update (J := J) (x := x) j b)
  exact he.symm ▸ (frozen_tested (x := unfilled J x) T j)

theorem rest_nodes (J : Finset ↥V) (w : Flow.Family)
    (z : ∀ i : ↥V, Fiber G v r {i.val}) (b : Item) :
    b ∈ nodes (join w (frozenOrder (rest J z))) ↔
      b ∈ nodes w ∨ ∃ i : ↥V, i ∉ J ∧ b ∈ nodes (z i).val := by
  rw [join,nodes_join,mem_union,stack_mem]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,place_free ((unassigned V J).equivFin.symm k),hk⟩
  rintro ⟨i,hi,he⟩
  obtain ⟨j,rfl⟩ := place_surjective i hi
  obtain ⟨k,rfl⟩ := (unassigned V J).equivFin.symm.surjective j
  exact ⟨k,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
