module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.ReplaceSlot

/-! Read a single insertion against any finite outer word, both in an occupied letter and on a gap site. -/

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

open Recovery.Local (Window Margin)
open Recovery.Local.Grid (selected mem_selected)
open Flow.Slot (scale Room)
open Filter
variable {Q : Probes n F q} {γ : ℝ} {r : Room F q η γ}
    {H : (↥D → J) → Jet ℂ n} {p : ℕ}

open Recovery.Local (cube core)
variable [Nonempty J] (hp : Full.Chart η P R) (g₀ : Full.Chart η Q R)
    (hr : Initial.Place.Invariant F R)
    (h : Stable η r.fit.one r.upper U Q K l)
    (hm : Margin F q v u s a)
    (hg : Prepared F q m p t a D d) {i : Site}

open Local.Probe (labels vary vary_apply)
open Recovery.Local (strip chamber)
variable (hu : u < 1/2) (hs : s ≤ 1)
    {Z : Values n (J → Mass F u)}
    (hz : ∀ j c, Z j c = widen (hm.inner.trans hm.outer).le η (U j c))
    {law : Letter.Pattern J → Jet ℂ n}
    (hl : GridReads η r.fit.one r.upper U P law)
    (hf : Flight K l H law) (w : Letter.Pattern J) (y : Site)

include hp g₀ hr h hg hl hf in
theorem read_strip (hi : Local.Grid.point (pitch m d) i ∈ strip v w.1 y) :
    pair (P Placement.empty)
      (sampleAt U D H r p t (hm.stripWindow hu hs w y)
        (fun j => letter U (labels w j)) (width m) d i) =
      (advanceLaw K)^[d] (insertAt law H i) w := by
  let B := chamber F hm.positive_outer w.1 y
  have hd := (GridLaw.pitch_of h.period d).scale B.small B.period
  refine landed hl hf hd.pos ?_
  rw [tagged_product]
  exact hg.sample hp g₀ hr h.positive H r (hm.stripWindow hu hs w y) hi hd
    (fun j => zoom_offset m d w.1 B.zoom.val j) (c₀ := fun _ => pitch m d)
    (fun _ => rfl) (forest_union m l d w.1) (fun j => emission K n l d (labels w j))
    (fun j => letter U (labels w j)) (fun j => h.ordinary g₀ hr d (labels w j))

def rawLetters (K : Reference.Channel (width m) J) (l : ℝ) (r : Room F q η γ)
    (U : Values n (J → Mass F q)) (H : (↥D → J) → Jet ℂ n) (u : ℝ) (d : ℕ) (i : Site) :
    Values n (J → Mass F u) :=
  fun k c => rawAt K l d η r.fit.one r.upper U H i c u k

include hp g₀ hr h hg hl hf hz in
theorem read_occupied (hi : Local.Grid.point (pitch m d) i ∈ cube v)
    (j : Fin w.1.card) :
    pair (P Placement.empty)
      (vary η r.fit.one hu Z ((chamber F hm.positive_outer w.1 0).layout hu) (labels w) j
        (rawLetters K l r U H u d i)) =
      (advanceLaw K)^[d] (insertAt law H (placeSite m d w.1 j + i)) w := by
  let B := chamber F hm.positive_outer w.1 0
  have hd := (GridLaw.pitch_of h.period d).scale B.small B.period
  rw [vary_apply]
  refine landed hl hf hd.pos ?_
  rw [tagged_product]
  exact marked_slot (r := r) hp g₀ hr h hm hg hz hi hu hd
    (fun j => zoom_offset m d w.1 B.zoom.val j) (fun _ => rfl)
    (forest_union m l d w.1) (labels w) j


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
