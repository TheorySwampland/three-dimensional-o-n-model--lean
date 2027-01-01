module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Far.External


/-! The fixed annulus functional is the exact difference of successive gap sums. The equality is preserved under finite ordinary expansions. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2600000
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
    (z : Fin w.1.card → Echo.Joint F q u n)

open Far.Halo (zone)
open Initial.Window (reduced shrink)
open Flow.Slot (Room)
open Link.Sheet (layer)

variable {γ : ℝ} {m l : ℕ} (hh : Room F u η γ)
    (C : Far.Halo F u (chamber F h.margin.positive_outer w.1 0).zoom m)
    (hr : F.ratio.val = (l:ℝ)) (hl : Odd l) (hl₀ : 1 < l) (hw : w.1 ⊆ box m)

local notation "T₀" => C.window (Chamber.small G) hu h.margin.small (Chamber.period G) h.margin.period
local notation "V₀" => (fun j => widen h₂ η (V j))
local notation "z₁" => Layout.assemble (Chamber.layout G hu) (raised h₂ x)

open Grid (level)

def distant (P₁ : Probes n F u) : Values n (Mass F u) →L[ℝ] ℝ :=
  (probe (P₁ Placement.empty) L).comp (Far.columnMap T₀ η hA hu V₀)

theorem distant_eq (Z : Values n (Mass F u)) :
    distant (η := η) hA hu h w L V C P₁ Z = L (pair (P₁ Placement.empty)
      (Window.column T₀ η hA hu V₀ (fun _ => Z))) := by
  rw [distant,ContinuousLinearMap.comp_apply,Far.columnMap_apply,probe_apply]

def group (m : ℕ) (η : Wide) (P₁ : Probes n F u) (z : Fin w.1.card → Echo.Joint F q u n) :=
  ∑ i ∈ box m, gap hA hu h hs w L V P₁ η z i

include p p' r hV hr hl hl₀ hw in
theorem difference (hx : Simple x) (j : ℕ) :
    distant (η := η) hA hu h w L V C P₁ (layer hh 1 j
      (Power.pure 1 (packed hA hu h w η (Echo.source η x Y)))) =
      group hA hu h hs w L V (level l m (j+1)) η P₁ (Echo.source η x Y) -
      group hA hu h hs w L V (level l m j) η P₁ (Echo.source η x Y) := by
  have he := fun i => strip_value p p' r hA hu h hs w L V hV x Y hx i
  have hd := Far.difference hl hl₀ (h.margin.outer.trans hu).le hw
    (fun y => L (D.density (points (I := w.1) x) y)) (fun i => (he i).1) j
  rw [distant_eq,annular p p' r hA hu h w L V hV x Y hh C hr hl hl₀ hw hx j]
  unfold group zone
  simp_rw [fun i => (he i).2]
  rw [hr]
  exact hd

variable {k₀ : Fin w.1.card → ℕ} (c : (i : Fin w.1.card) → Fin (k₀ i) → ℝ)
    (Z : (i : Fin w.1.card) → Fin (k₀ i) → Echo.Joint F q u n)

theorem group_sum (m : ℕ) :
    group hA hu h hs w L V m η P₁ (fun i => ∑ j, c i j • Z i j) =
      ∑ t : ∀ j, Fin (k₀ j), (∏ j, c j (t j)) •
        group hA hu h hs w L V m η P₁ (fun j => Z j (t j)) := by
  simp only [group,gap_sum,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem pure_sum {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : Type} [Fintype ι] (t : Jet ℂ n) (e : ι → ℝ) (y : ι → B) :
    Power.pure t (∑ i, e i • y i) = ∑ i, e i • Power.pure t (y i) := by
  funext j
  simp only [Power.pure,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

include p p' r hV hr hl hl₀ hw in
theorem finite_difference (hz : ∀ i, z i ∈ Echo.space v P P₁ D η) (j : ℕ) :
    distant (η := η) hA hu h w L V C P₁ (layer hh 1 j (Power.pure 1 (packed hA hu h w η z))) =
      group hA hu h hs w L V (level l m (j+1)) η P₁ z -
      group hA hu h hs w L V (level l m j) η P₁ z := by
  choose k c x Y hx he using fun i => Echo.finite (hz i)
  rw [funext he,packed_sum,pure_sum,map_sum,map_sum,group_sum,group_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul,map_smul,← smul_sub]
  exact congrArg (_ • ·) (difference p p' r hA hu h hs w L V hV
    (fun i => x i (t i)) (fun i => Y i (t i)) hh C hr hl hl₀ hw (fun i => (hx i _).plain) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
