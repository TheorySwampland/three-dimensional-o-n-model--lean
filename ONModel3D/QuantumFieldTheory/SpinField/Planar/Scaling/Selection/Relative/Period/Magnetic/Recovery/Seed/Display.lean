module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Canopy

/-! A finite letter observable is displayed by a graph if every exterior test agrees with a panel on its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

def Displays (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (J → Mass F q)) (P : Probes n F u) (e : ℝ) (X : Finset Site)
    (f : (Site → J) → Jet ℂ n) (x : Values n (Mass F u)) :=
  ∃ (C : Layout F q u X.card) (w : (↥X → J) → Jet ℂ n),
    OnGrid X C e ∧ (∀ z : Site → J, w (X.restrict z) = f z) ∧
    x - panel η hA hq U C w ∈ kernel P

theorem Displays.congr (h : Displays η hA hq U P e X f x) (hxy : y - x ∈ kernel P) :
    Displays η hA hq U P e X f y := by
  obtain ⟨A,w,ha,hw,hx⟩ := h
  exact ⟨A,w,ha,hw,by simpa only [sub_add_sub_cancel] using (kernel P).add_mem hxy hx⟩

theorem Displays.contained (h : Displays η hA hq U P e X f x) : Contained q u e X := by
  obtain ⟨_,_,ha,_⟩ := h
  exact ha.contains

theorem Displays.of_panel (hc : OnGrid X C e) (w : (↥X → J) → Jet ℂ n)
    (hw : ∀ z : Site → J, w (X.restrict z) = f z) :
    Displays η hA hq U P e X f (panel η hA hq U C w) :=
  ⟨C,w,hc,hw,by rw [sub_self]; exact (kernel P).zero_mem⟩

variable (p : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (hv : ∑ a, letter U a = Power.pure 1 (point η (Initial.Place.blank F q)))

include p hr hv in
theorem Displays.read [Nonempty J] (h : Displays η hA hq U P e D f x)
    (hc : OnGrid X C e) (hD : D ⊆ X) (ho : Exterior F u O) :
    pair (P O) x = pair (P O) (panel η hA hq U C (f ∘ extend)) := by
  obtain ⟨A,w,ha,hw,hx⟩ := h
  have he : f ∘ extend = fun z : ↥X → J => w (Meet.Reading.project hD z) := by
    funext z
    rw [Function.comp_apply,← hw,extend_restrict hD]
  rw [he,panel_subset hA hq U p hr ho hv hc ha hD]
  exact equal_tests hx ho

include p hr hv in
theorem Displays.equal [Nonempty J] (h : Displays η hA hq U P e X f x)
    (hy : Displays η hA hq U P e D f y) (hD : D ⊆ X) : x - y ∈ kernel P := by
  obtain ⟨A,w,ha,hw,hx⟩ := (show Displays η hA hq U P e X f x from h)
  rw [mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero,Displays.read (f := f) (x := x) p hr hv ⟨A,w,ha,hw,hx⟩ ha (Subset.refl X) ho,
    hy.read p hr hv ha hD ho]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
