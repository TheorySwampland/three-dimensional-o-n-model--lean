module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Prepared

/-! Summing out the parent letter of a marked cell removes the entire tree by vacuum padding. -/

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

include hp g₀ hr h hg in
omit [Nonempty J] in
theorem plain_sample (hi : Local.Grid.point (pitch m d) i ∈ cube v) :
    Displays η r.fit.one r.upper U P (pitch m d) (StatisticalMechanics.move i D)
      (translated H i) (sampleAt U D H r p t hm.blank.window Fin.elim0 (width m) d i) := by
  have he : UnionOf (k := 0) Fin.elim0 Fin.elim0 ∅ := by
    intro z
    simp
  have hd : GridLaw F (hm.blank.window.zoom.val * pitch m d) :=
    (GridLaw.pitch_of h.period d).scale (a := hm.blank.window.zoom) (le_refl 1) hm.blank.window.period
  have hs := hg.sample (U := U) hp g₀ hr h.positive H r hm.blank.window hi hd
    (fun j => Fin.elim0 j) (c₀ := Fin.elim0) (fun j => Fin.elim0 j)
    he Fin.elim0 Fin.elim0 (fun j => by exact Fin.elim0 j)
  have hz : hm.blank.window.zoom.val = 1 := rfl
  simpa only [hz,one_mul,empty_union,Fin.prod_univ_zero,mul_one] using hs

include hp g₀ hr h hm hg in
omit [Nonempty J] in
theorem raw_point (hi : Local.Grid.point (pitch m d) i ∈ cube v) (c : J) :
    Displays η r.fit.one r.upper U P (pitch m d) (footprint m l d D i)
      (coupled K l d H i c) (rawAt K l d η r.fit.one r.upper U H i c u) := by
  have hs := plain_sample (r := r) hp g₀ hr h hm hg (H := H) hi
  exact rawAt_display H i c (footprint_fits h (hm.inner.trans hm.outer).le d i hs.contained) h.period

include hp g₀ hr h hg in
theorem plain_sum (hi : Local.Grid.point (pitch m d) i ∈ cube v) :
    (∑ c, rawAt K l d η r.fit.one r.upper U H i c u) -
      sampleAt U D H r p t hm.blank.window Fin.elim0 (width m) d i ∈ kernel P := by
  have he (z : Site → J) :
      translated H i z = ∑ c, (1:ℝ) • coupled K l d H i c z := by
    simp only [one_smul,coupled,← mul_sum,emission_total h.total,mul_one]
  have hy := Displays.average (hA := r.fit.one) (hq := r.upper) (fun _ => 1) (coupled K l d H i) (fun j => rawAt K l d η r.fit.one r.upper U H i j u)
    (fun c => raw_point (r := r) hp g₀ hr h hm hg hi c (H := H)) he
  simp only [one_smul] at hy
  exact hy.equal hp hr h.empty (plain_sample (r := r) hp g₀ hr h hm hg hi) subset_union_right


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
