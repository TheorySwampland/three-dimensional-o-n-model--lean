module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Portion

/-! Sum the insertion over the full parent cell and control the error modulo exterior tests. -/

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

def harvest (K : Reference.Channel (width m) J) (l v : ℝ) (r : Room F q η γ)
    (U : Values n (J → Mass F q)) (H : (↥D → J) → Jet ℂ n) (u : ℝ) (d : ℕ) :
    Values n (J → Mass F u) :=
  fun j c => ∑ i ∈ selected (pitch m d) (cube v), rawAt K l d η r.fit.one r.upper U H i c u j

omit [Nonempty J] in
theorem harvest_letter (c : J) :
    letter (harvest K l v r U H u d) c =
      ∑ i ∈ selected (pitch m d) (cube v), rawAt K l d η r.fit.one r.upper U H i c u := by
  funext j
  simp only [letter,harvest,Finset.sum_apply]

include hp g₀ hr h hg in
theorem harvest_eq :
    (∑ c, letter (harvest K l v r U H u d) c) -
      slab U D H r p t hm.blank.window Fin.elim0 (width m) d ∈ kernel P := by
  simp only [harvest_letter,slab]
  rw [sum_comm,← show pitch m d = ((width m:ℝ)^d)⁻¹ from rfl,← sum_sub_distrib]
  exact (kernel P).sum_mem fun i hi => plain_sum (r := r) hp g₀ hr h hm hg
    ((mem_selected Metric.isBounded_ball (pitch_pos m d)).mp hi)

include hp g₀ hr h in
theorem harvest_total (ha : Aperture F q v u s (width m) a) {V : Values n (Mass F q)}
    (hs : Samples U D H r p t a (width m) P V)
    (he : ∀ᶠ d in atTop, Prepared F q m p t a D d) :
    Small (kernel P) (fun d => (∑ c, letter (harvest K l v r U H u d) c) -
      ha.margin.total η r.fit.one r.upper V) := by
  refine (hs.total ha).eventual ?_
  filter_upwards [he] with d hd
  rw [sub_sub_sub_cancel_right]
  exact harvest_eq hp g₀ hr h ha.margin hd


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
