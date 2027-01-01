module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Ball
import Mathlib.Tactic.Linarith

/-! All ordinary legs stay uniformly away from the uncovered set. The separation can depend on the word and on its child scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F u u k) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

open Current.Multiple (norm_le_radius)

variable (hqu : q ≤ u) (x : Fin k → Flow.Slot.Local F q)

def Away (w : Family) (S : Set (Point 2)) :=
  ∀ i, ∃ c > 0, ∀ z ∈ S, c ≤ radius (z - (w.2 i).center)

include hA in
theorem inside {a : Item} {i : Fin k} (ha : a ∈ nodes (L.families (raised hqu x) i)) :
    ‖a.center - L.center i‖ < (L.scale i).val*q := by
  obtain ⟨j,rfl⟩ := mem_nodes.mp ha
  refine (lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le hA)
    (Item.last_pos F.ratio_ge ((L.families (raised hqu x) i).2 j)))).trans ?_
  exact Placement.inside_place (x i).property (L.center i) (L.scale i) j

include hA in
theorem away_assembly {S : Set (Point 2)} (hv : q < v)
    (hs : ∀ i, ∀ z ∈ S, (L.scale i).val*v ≤ ‖z-L.center i‖) :
    Away (L.assemble (raised hqu x)).val S := by
  intro j
  let w := (L.assemble (raised hqu x)).val
  have hj : w.2 j ∈ nodes (stack (L.families (raised hqu x))) := mem_nodes.mpr ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := (Initial.Place.stack_mem _ _).mp hj
  have hh := inside L hA hqu x hi
  refine ⟨(L.scale i).val*(v-q),mul_pos (L.scale i).property (sub_pos.mpr hv),fun z hz => ?_⟩
  change _ ≤ radius (z-(w.2 j).center)
  apply le_trans _ (norm_le_radius _)
  have ht := norm_sub_le (z-(w.2 j).center) (L.center i-(w.2 j).center)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (L.center i)] at ht
  linarith only [ht,hh,hs i z hz]

include hA ho hp in
theorem away_exterior (hu₀ : 0 < u) (hv : v < u) :
    Away O (cube v) := by
  intro j
  have hh := Word.outside_norm ho hu₀ hp hA j
  refine ⟨u-v,sub_pos.mpr hv,fun z hz => ?_⟩
  apply le_trans _ (norm_le_radius _)
  have ht := norm_le_norm_sub_add (O.2 j).center z
  rw [norm_sub_rev] at ht
  linarith only [ht,hh,mem_cube.mp hz]

include hA ho hp in
theorem away (h : Margin F q v u s a) :
    Away (join O (L.assemble (raised hqu x)).val) (core v L) := by
  let w := (L.assemble (raised hqu x)).val
  intro j
  let t := (join O w).2 j
  have hj : t ∈ nodes (join O w) := mem_nodes.mpr ⟨j,rfl⟩
  rw [Mark.Tree.nodes_join,Finset.mem_union] at hj
  change ∃ c > 0, ∀ z ∈ core v L, c ≤ radius (z-t.center)
  rcases hj with hj|hj
  · obtain ⟨i,hi⟩ := mem_nodes.mp hj
    rw [← hi]
    obtain ⟨c,hc,he⟩ := away_exterior hA ho hp (h.positive.trans (h.inner.trans h.outer)) h.outer i
    exact ⟨c,hc,fun z hz => he z hz.1⟩
  obtain ⟨i,hi⟩ := mem_nodes.mp hj
  rw [← hi]
  exact away_assembly L hA hqu x h.inner (fun i z hz => (core_iff.mp hz).2 i) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end
