module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Forcing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Symmetry


/-! Pass the fixed annulus through the exterior kernel. The shrink by a period power is an ordinary unary placement, even at level zero. -/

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

theorem layer_eq (h₀ : 0 ≤ u) (j : ℕ) (Z : Values n (Mass F u)) :
    layer hh 1 j Z =
      multiply n ((Local.Point.single u F j h₀).product η hA hu) (fun _ => Z) := by
  have he : layer hh 1 j Z = fun i => shrink hh j (Z i) := by
    refine expand_ext fun T => ?_
    rw [layer,Radial.graded,ContinuousLinearMap.comp_apply,Power.evaluate_pow,one_pow,one_mul]
    rfl
  rw [he]
  let f := (Local.Point.single u F j h₀).product η hA hu
  have hz : (fun _ : Fin 1 => Z) = Function.update
      (fun _ => Power.pure 1 (0 : Mass F u)) 0 Z := by
    funext i
    rw [Subsingleton.elim i 0,Function.update_self]
  rw [hz,Level.one_slot f 0 (fun _ => 0)]
  funext i
  rw [← Local.Point.single_eq η hA hu h₀ hh j (Z i)]
  refine congrArg f (funext fun l => ?_)
  rw [Subsingleton.elim l 0,Function.update_self]

include p' r in
theorem distant_congr {Z Z' : Values n (Mass F u)} (hz : Z - Z' ∈ kernel P₁) (j : ℕ) :
    distant (η := η) hA hu h w L V C P₁ (layer hh 1 j Z) =
      distant (η := η) hA hu h w L V C P₁ (layer hh 1 j Z') := by
  have he : layer hh 1 j Z - layer hh 1 j Z' ∈ kernel P₁ := by
    rw [layer_eq hA hu hh h.margin.positive_outer.le,layer_eq hA hu hh h.margin.positive_outer.le]
    exact Level.replaceAll p' p' r.low _ hA hu (fun _ => hz)
  have hx := Level.window p' p' r.low hA hu T₀ V₀
    (U := fun _ => layer hh 1 j Z) (W := fun _ => layer hh 1 j Z') (fun _ => he)
  have hy := mem_kernel.mp hx _ (Full.exterior_empty F u)
  rw [pair_sub,sub_eq_zero] at hy
  rw [distant_eq,distant_eq,hy]

open MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {M : ℕ}
    {Z : ι → MvPowerSeries ι ℝ} {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    (S : Link.Sheet hn ψ hh o y)

theorem endpoint (hγ : 1 < γ) :
    ∃ Q : Values n (Mass F u) →L[ℝ] ℝ, ∀ X c,
      Tendsto (fun k => ∑ j ∈ Finset.range k,
        distant (η := η) hA hu h w L V C S.probes (layer hh 1 j X))
        atTop (𝓝 c) → Q X = c := by
  refine S.far hγ _ (fun X hx => ?_)
  rw [distant_eq]
  change L (pair (exteriorRead hn ψ hA hu η o y Placement.empty) _) = _
  rw [Full.read_empty hA hu η o hn ψ S.analytic,← Far.functional_apply]
  exact Far.annihilate T₀ η hA hu V₀ hn ψ o S.analytic S.invariant
    (C.window_open (Chamber.small G) hu h.margin.small (Chamber.period G) h.margin.period) L X hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
