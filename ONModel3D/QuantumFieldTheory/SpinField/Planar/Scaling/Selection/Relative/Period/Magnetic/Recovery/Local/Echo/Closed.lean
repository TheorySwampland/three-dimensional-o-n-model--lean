module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Form


/-! The finite span of the ordinary response pairs is closed under the complete word recursion. -/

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

variable (hqu : q ≤ u) (hq : q < 1/2)
    (T : Layout F u q k) (h : Margin F q v u s a)
    (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q))

local notation "J" => Joint F q u n


variable (hc : Seed.Clearance (h.window L hs).window) (hf : Total.Fits L v)
    (ht : T.center = L.center) (ha : T.scale = L.scale) (hv : Recognizes P₀ D V)

def source (η : Wide) (x : Fin k → Flow.Slot.Local F q) (Y : Fin k → Values n (Mass F u)) :
    Fin k → J := fun i => (point η (x i),Y i)

theorem primary_eq (x : Flow.Slot.Local F q) (Y : Values n (Mass F u)) :
    primary η hqu (point η x,Y) = point η (includeLocal hqu x) :=
  widen_point hqu η x

theorem extra_eq (x : Fin k → Flow.Slot.Local F q) (Y : Fin k → Values n (Mass F u)) :
    extra L hA hq h hs V η (source η x Y) = complement L hA x h hs hq η V := by
  unfold complement Window.column
  rw [← funext ((h.window L hs).window.product_apply η hA hq),Level.front]
  rfl

include p p' r hc hf ht ha hv

theorem advance_atom (x : Fin k → Flow.Slot.Local F q) (Y : Fin k → Values n (Mass F u))
    (hx : ∀ i, Atom v P P₁ D (x i) (Y i)) :
    advance L hA hu hqu hq T h hs V η (source η x Y) ∈ space v P P₁ D η := by
  let z := raised hqu x
  have he : (T.assemble z).val = (L.assemble z).val := by
    refine congrArg stack (show T.families z = L.families z from ?_)
    funext j
    rw [Layout.families,Layout.families,ht,ha]
  have hh : (fun i => primary η hqu (source η x Y i)) = point η ∘ z :=
    funext fun i => primary_eq hqu _ _
  have h₁ : Simple z := fun i => (hx i).plain
  rw [advance,hh,extra_eq]
  change (T.product η hA hu (fun i => point η (z i)),_) ∈ _
  rw [T.product_point]
  refine generated ⟨h₁.assemble T,fun O ho hp => ?_⟩
  rw [he]
  have he' (i : Fin k) : child L hA hu hqu η (source η x Y) i =
      insert (η := η) L hA hu (point η ∘ z) Y i := by
    rw [child,hh]
    rfl
  simp_rw [he']
  exact parent p p' r L hA hu ho hp hqu x Y h hs hq hv hf hc hx

theorem closed (z : Fin k → J) (hz : ∀ i, z i ∈ space v P P₁ D η) :
    advance L hA hu hqu hq T h hs V η z ∈ space v P P₁ D η := by
  choose m c x Y hx he using fun i => finite (hz i)
  rw [funext he,advance_sum]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  exact advance_atom p p' r L hA hu hqu hq T h hs V hc hf ht ha hv
    (fun i => x i (t i)) (fun i => Y i (t i)) (fun i => hx i _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end
