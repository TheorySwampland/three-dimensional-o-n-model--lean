module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Band


/-! Identify a distant shell with the same packed word on the fixed band. The two scaling factors cancel against the three-dimensional volume. -/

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

include r hr hl hl₀ hw hA

theorem dilate (hx : Simple x) (j : ℕ) (y : zone F m) :
    C.zoom.val^3 • D.density (Word.output (fun _ => reduced hh j z₁) T₀) (C.zoom.val • y.val) =
      (F.ratio.val^j)^3 • D.density (points (I := w.1) x) (F.ratio.val^j • y.val) := by
  let d := C.zoom * scale F j
  have hi := Mark.plain_interior r.fit (valid hu G h₂ x).1 (plain x hx)
  have ha := band_outside j y (h.margin.outer.trans hu).le hr hl hl₀ hw
  have he := r.affine _ hi _ (distinct hA x ha h.margin.inner) 0 d
  have hd : d.val * F.ratio.val^j = C.zoom.val := by
    change C.zoom.val * (scale F j).val * F.ratio.val^j = _
    rw [Flow.Slot.scale_val,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ F.ratio.property.ne'),mul_one]
  rw [zero_add,smul_smul,hd] at he
  rw [reduced_output hu h w x hh C j,← he,smul_smul,← mul_pow,mul_comm _ d.val,hd]

include p p' hV

theorem annular (hx : Simple x) (j : ℕ) :
    L (pair (P₁ Placement.empty)
      (Window.column T₀ η hA hu V₀ (fun _ => layer hh 1 j
        (Power.pure 1 (packed hA hu h w η (Echo.source η x Y)))))) =
      ∫ y in zone F m, (F.ratio.val^j)^3 * L (D.density (points (I := w.1) x)
        (F.ratio.val^j • y)) := by
  have he := Word.column p' p' r hA hu (fun _ => reduced hh j z₁) (Full.exterior_empty F u)
    T₀ (wide p p' h V hV) h.margin.positive_outer (fun i => Fin.elim0 i)
    (reduced_plain hu h w x hh hx j) (C.cleared (Chamber.small G) hu h.margin.small (Chamber.period G) h.margin.period) L
  rw [packed_point,layer,Radial.graded_pure,one_pow,one_mul,Initial.Window.shrink_point,he.2]
  refine setIntegral_congr_fun (Grid.measurable_band _ _ _) fun y hy => ?_
  rw [Full.empty_join]
  have hh' := congrArg L (dilate r hA hu h w x hh C hr hl hl₀ hw hx j ⟨y,hy⟩)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh'
  exact hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
