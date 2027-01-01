module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Closed


/-! Identify every open-cell contribution with a density integral in physical coordinates, independently of its placement scale. -/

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

def stripGraph (η : Wide) (z : Fin w.1.card → J) (i : Site) : Values n (Mass F u) :=
  (h.margin.stripWindow hu hs w i).column η hA h₁ V
    (fun j => Power.pure 1 (z j).1)

def gap (P₁ : Probes n F u) (η : Wide) (z : Fin w.1.card → J) (i : Site) :=
  L (pair (P₁ Placement.empty) (stripGraph hA hu h hs w V η z i))

variable (x : Fin w.1.card → Flow.Slot.Local F q)
    (Y : Fin w.1.card → Values n (Mass F u))

include p p' r hV

theorem strip_value (hx : Simple x) (i : Site) :
    IntegrableOn (fun y => L (D.density (points (I := w.1) x) y)) (strip v w.1 i) ∧
      gap hA hu h hs w L V P₁ η (Echo.source η x Y) i =
        ∫ y in strip v w.1 i, L (D.density (points (I := w.1) x) y) := by
  let C := chamber F h.margin.positive_outer w.1 i
  let T := h.margin.stripWindow hu hs w i
  have h₀ := Full.exterior_empty F u
  have hi := Mark.plain_interior r.fit (valid hu C h₂ x).1 (plain x hx)
  have he : Word.output x T = place 0 C.zoom (points (I := w.1) x) :=
    (from_points hu C h₂ x).symm
  refine Total.window_pair hA h₁ p' Placement.empty T V
    (fun j => Power.pure 1 (point η (x j))) L _ (fun y => ?_)
  have ha := r.affine _ hi _ (distinct hA x ((mem_strip (h.margin.outer.trans hu).le).mp
    y.property).2 h.margin.inner) 0 C.zoom
  rw [zero_add] at ha
  rw [Word.read_front p p' r hA h₁ x h₀ T hV h.margin.positive (fun j => Fin.elim0 j)
      hx (h.strip hu hs w i),Full.empty_join,he,mul_pow,show T.zoom = C.zoom from rfl,
    mul_comm (C.zoom.val^3),mul_smul,ha,map_smul,smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ a.property.ne')]

theorem strips (hx : Simple x) :
    HasSum (gap hA hu h hs w L V P₁ η (Echo.source η x Y))
      (L (∫ y in outside v w.1, D.density (points (I := w.1) x) y)) := by
  have hi := integrable r hA hu G h₂ x hx h.margin.inner
  have he := fun i => (strip_value p p' r hA hu h hs w L V hV x Y hx i).2
  rw [funext he]
  change HasSum _ (L.toContinuousLinearMap _)
  rw [← L.toContinuousLinearMap.integral_comp_comm hi]
  exact strip_sum (h.margin.outer.trans hu).le (L.toContinuousLinearMap.integrable_comp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
