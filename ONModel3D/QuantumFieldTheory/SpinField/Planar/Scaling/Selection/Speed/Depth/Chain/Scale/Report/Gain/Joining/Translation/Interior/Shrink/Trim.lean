module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Rest

/-! Use the priced equality on all point tuples to remove a fixed slot even when all of the other letters are general signed measures. -/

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

theorem trimmed (χ : Wide) (J : Finset ↥V)
    (T : Table.Map (Frozen G v r V)) (S : Table.Map (Frozen G v r (unassigned V J)))
    (a : ∀ i : ↥V, Fiber G v r {i.val})
    (he : ∀ z : ∀ i : ↥V, Fiber G v r {i.val}, (∀ i ∈ J, z i = a i) →
      frozenPrice χ (frozenOrder z) * T (frozenOrder z) =
        frozenPrice χ (frozenOrder (rest J z)) * S (frozenOrder (rest J z)))
    (hx : ∀ i ∈ J, x i = point χ (a i)) :
    N.eval _ (frozen x) T = N.eval _ (frozen (unfilled J x)) S := by
  refine frozen_on χ Jᶜ (f := fun x => N.eval _ (frozen x) T)
    (g := fun x => N.eval _ (frozen (unfilled J x)) S) (fun _ i _ => frozen_tested T i)
    (fun _ i hi => rest_tested S i (mem_compl.mp hi)) a ?_ x ?_
  · intro z hz
    change N.eval _ (frozen (fun i => point χ (z i))) T =
      N.eval _ (frozen (fun i => point χ (rest J z i))) S
    rw [frozen_value,frozen_value]
    exact he z (fun i hi => hz i (fun h => mem_compl.mp h hi))
  intro i hi
  exact hx i (by simpa only [mem_compl,not_not] using hi)

theorem erase_pair (χ : Wide) (i : ↥V) (b : Fiber G v r {i.val})
    (T : Table.Map (Frozen G v r V)) (S : Table.Map (Frozen G v r (unassigned V {i})))
    (he : ∀ z : ∀ j : ↥V, Fiber G v r {j.val}, z i = b →
      frozenPrice χ (frozenOrder z) * T (frozenOrder z) =
        frozenPrice χ (frozenOrder (rest {i} z)) * S (frozenOrder (rest {i} z))) :
    N.eval _ (frozen (Function.update x i (point χ b))) T = N.eval _ (frozen (unfilled {i} x)) S := by
  let a := fun j : ↥V => unit G v r {j.val}
  have hh : unfilled {i} (Function.update x i (point χ b)) = unfilled {i} x := by
    funext j
    have hn : place V {i} j ≠ i := fun h => place_free j (mem_singleton.mpr h)
    exact update_of_ne hn _ _
  rw [← hh]
  refine trimmed χ {i} T S (Function.update a i b) ?_ ?_
  · exact fun z hz => he z ((hz i (mem_singleton_self _)).trans (update_self ..))
  intro j hj
  rw [mem_singleton.mp hj,update_self,update_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
