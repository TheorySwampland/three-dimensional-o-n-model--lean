module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Strip


/-! Read the high jet on the packed word and the sum of the occupied responses. Their difference is the sum of all open-cell readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {w t : Family}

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
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

open Echo (raised Atom)
open Chamber (site)
open Initial.Place (compose)
open Flow.Slot (scale)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Current.Multiple (norm_le_radius)

variable {A : Type} {I : Finset Site} {i : Site}
    (B₀ : Chamber F u I i) (hqu : q ≤ u)
    (x : Fin I.card → Flow.Slot.Local F q)
    (Y : Fin I.card → Values n (Mass F u))

variable {b : ℝ} (h : Seed.Aperture F q v u s b a) (hs : s ≤ 1)
    (w : Letter.Pattern A) (L : Dual ℝ (Jet ℂ n))
    (V : Values n (Mass F q)) (hV : Recognizes P₀ D V)
    {P₂ : Probes (n+1) F u} (p₂ : Full.Chart η P₂ H)

local notation "J" => Echo.Joint F q u n
local notation "G" => chamber F h.margin.positive_outer (Sigma.fst w) 0
local notation "h₁" => h.margin.inner.trans (h.margin.outer.trans hu)
local notation "h₂" => le_of_lt (h.margin.inner.trans h.margin.outer)

variable (x : Fin w.1.card → Flow.Slot.Local F q)
    (Y : Fin w.1.card → Values n (Mass F u))
    (z : Fin w.1.card → J)

def packed (η : Wide) (z : Fin w.1.card → J) :=
  (Chamber.layout G hu).product η hA hu (fun i => Echo.primary η h₂ (z i))

def score (P₂ : Probes (n+1) F u) (η : Wide) (z : Fin w.1.card → J) :=
  L (Jet.dot n (Full.testAt (P₂ Placement.empty) (packed hA hu h w η z)))

def marked (P₁ : Probes n F u) (η : Wide) (z : Fin w.1.card → J) :=
  ∑ j, L (pair (P₁ Placement.empty) (Echo.child (Chamber.layout G hu) hA hu h₂ η z j))

theorem packed_point :
    packed hA hu h w η (Echo.source η x Y) =
      point η ((Chamber.layout G hu).assemble (raised h₂ x)) := by
  have he : (fun i => Echo.primary η h₂ (Echo.source η x Y i)) =
      (fun i => point η (raised h₂ x i)) := funext fun i => Echo.primary_eq h₂ _ _
  rw [packed,he,Layout.product_point]

include p₂ in
theorem score_point :
    score hA hu h w L P₂ η (Echo.source η x Y) =
      L (Jet.dot n (H ((Chamber.layout G hu).assemble (raised h₂ x)).val)) := by
  rw [score,packed_point,p₂.point_eq,Full.empty_join]

theorem marked_point :
    marked hA hu h w L P₁ η (Echo.source η x Y) =
      L (pair (P₁ Placement.empty) (∑ j, Echo.insert (η := η)
        (Chamber.layout G hu) hA hu (point η ∘ raised h₂ x) Y j)) := by
  have he : (fun i => Echo.primary η h₂ (Echo.source η x Y i)) =
      point η ∘ raised h₂ x := funext fun i => Echo.primary_eq h₂ _ _
  rw [marked,Level.pair_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Echo.child,he]; rfl

include p p' r hV p₂ in
theorem price (hx : ∀ j, Atom v P P₁ D (x j) (Y j)) :
    HasSum (gap hA hu h hs w L V P₁ η (Echo.source η x Y))
      (score hA hu h w L P₂ η (Echo.source η x Y) -
       marked hA hu h w L P₁ η (Echo.source η x Y)) := by
  rw [score_point hA hu h w L p₂,marked_point,
    ← whole p' r hA hu G h₂ x Y h.margin.inner h.margin.outer hx,map_add,add_sub_cancel_right]
  exact strips p p' r hA hu h hs w L V hV x Y (fun i => (hx i).plain)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
