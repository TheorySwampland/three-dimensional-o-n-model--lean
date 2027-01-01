module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.GridLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Enlarge

/-! The insertion and the parent letter use one shared assignment on the union of their supports. -/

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

open StatisticalMechanics (moveIndex)

def footprint (m : ℕ) (l : ℝ) (d : ℕ) (D : Finset Site) (i : Site) :=
  crown m l d ∪ StatisticalMechanics.move i D

def jointWord (K : Reference.Channel (width m) J) (l : ℝ) (d : ℕ)
    (H : (↥D → J) → Jet ℂ n) (i : Site) (c : J)
    (z : ↥(footprint m l d D i) → J) :=
  H (Meet.Reading.project (show StatisticalMechanics.move i D ⊆ footprint m l d D i
    from subset_union_right) z ∘ moveIndex i D) *
  algebraMap ℝ (Jet ℂ n) (privateLaw K l d
    (Meet.Reading.project (show crown m l d ⊆ footprint m l d D i from subset_union_left) z) c)

def rawAt (K : Reference.Channel (width m) J) (l : ℝ) (d : ℕ)
    (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (J → Mass F q)) (H : (↥D → J) → Jet ℂ n)
    (i : Site) (c : J) (u : ℝ) : Values n (Mass F u) :=
  if h : ∃ C : Layout F q u (footprint m l d D i).card, OnGrid (footprint m l d D i) C (pitch m d)
    then panel η hA hq U h.choose (jointWord K l d H i c)
  else 0

theorem rawAt_display (H : (↥D → J) → Jet ℂ n) (i : Site) (c : J)
    (hc : Contained q u (pitch m d) (footprint m l d D i))
    (hp : ∃ p : ℤ, (width m:ℝ) = F.period^p) :
    Displays η hA hq U P (pitch m d) (footprint m l d D i) (coupled K l d H i c)
      (rawAt K l d η hA hq U H i c u) := by
  have he := grid_layout F hq (pitch_pos m d) (pitch_small m d) (pitch_period d hp) hc
  rw [rawAt,dite_eq_left he]
  exact Displays.of_panel he.choose_spec _ (fun _ => rfl)

variable {Q : Probes n F q}
    (p : Full.Chart η P R) (g₀ : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (h : Stable η hA hq U Q K l) (h₀ : q ≤ u)

include h h₀ p g₀ hr in
theorem elevated (d : ℕ) (j : J) :
    Displays η hA hq U P (pitch m d) (crown m l d) (emission K n l d j)
      (fun k => widen h₀ η (letter U j k)) :=
  (h.ordinary g₀ hr d j).enlarge p g₀ h₀

include h h₀ in
theorem footprint_fits (d : ℕ) (i : Site)
    (hc : Contained q u (pitch m d) (StatisticalMechanics.move i D)) :
    Contained q u (pitch m d) (footprint m l d D i) := by
  obtain ⟨A,ha,_⟩ := h.active
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · exact (ha.crown_fits d z hz).trans h₀
  exact hc z hz


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
