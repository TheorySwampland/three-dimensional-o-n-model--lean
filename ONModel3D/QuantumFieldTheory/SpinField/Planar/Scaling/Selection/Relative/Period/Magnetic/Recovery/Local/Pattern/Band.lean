module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Far.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Far.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Enlarge
import Mathlib.Tactic.Ring

/-! Normalize the band measurement at every scale. Its tail is the original packed ordinary word shrunk by one common factor. -/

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

theorem band_outside (j : ℕ) (y : zone F m) (hv : v ≤ 1/2)
    (hr : F.ratio.val = (l:ℝ)) (hl : Odd l) (hl₀ : 1 < l) (hw : I ⊆ box m) :
    F.ratio.val^j • y.val ∈ outside v I := by
  have hy : F.ratio.val^j • y.val ∈ Grid.band F.ratio.val (Grid.edge m) j := by
    rw [← Far.band_scaled F.ratio.property]
    exact ⟨y.val,y.property,rfl⟩
  rw [hr,Grid.band_eq hl hl₀ hv hw] at hy
  rw [hr]
  exact hy.1.2

include p p' hV in
theorem wide : Recognizes P₁ D V₀ := by
  intro O hO ht
  rw [Seed.enlarge_pair p' p h₂]
  exact hV O hO ht

theorem resized (j : ℕ) (w : Flow.Slot.Local F u) :
    (reduced hh j w).val = place 0 (scale F j) w.val := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  let t := (w.val.2 i).scale (scale F j)
  change t = Placement.shift 0 t
  cases t <;> simp [Placement.shift]

theorem reduced_output (j : ℕ) :
    Word.output (fun _ => reduced hh j z₁) T₀ =
      place 0 (C.zoom * scale F j) (points (I := w.1) x) := by
  rw [Word.output,Local.Point.stack_one,resized,← from_points hu G h₂ x]
  change place 0 C.inner (place 0 (scale F j) (place 0 (Chamber.zoom G) _)) = _
  rw [compose_place (0,scale F j) (0,(Chamber.zoom G))]
  rw [compose_place (0,C.inner) (compose (0,scale F j) (0,(Chamber.zoom G)))]
  have he : compose (0,C.inner) (compose (0,scale F j) (0,(Chamber.zoom G))) =
      (0,C.zoom * scale F j) := by
    apply Prod.ext
    · simp [compose]
    apply Subtype.ext
    change C.inner.val*((scale F j).val*(Chamber.zoom G).val) =
      (C.inner.val*(Chamber.zoom G).val)*(scale F j).val
    ring
  rw [he]

theorem reduced_plain (hx : Simple x) (j : ℕ) :
    Simple (fun _ : Fin 1 => reduced hh j z₁) := by
  intro _
  rw [resized]
  exact Word.plain_place ((show Simple (raised h₂ x) from hx).assemble _) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
