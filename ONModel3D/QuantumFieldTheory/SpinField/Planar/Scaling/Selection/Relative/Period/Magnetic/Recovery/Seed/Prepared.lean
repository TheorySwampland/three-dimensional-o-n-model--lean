module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Adjacent

/-! A sufficiently fine lattice scale makes the whole insertion fit in a single aperture. -/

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

structure Prepared (F : Network.Flow.Frame κ) (q : ℝ) (m p t : ℕ)
    (a : Spacing) (D : Finset Site) (d : ℕ) : Prop where
  fits : (scale F (p*(d-t))).val * (Cylinder.extent D + q) ≤ q
  step : a.val * (scale F (p*(d-t))).val = pitch m d

theorem prepared (F : Network.Flow.Frame κ) (hh : F.ratio.val^p = (width m:ℝ))
    (hm : 1 < (width m:ℝ)) (hq : 0 < q) (ha : a.val = pitch m t) (D : Finset Site) :
    ∀ᶠ d : ℕ in atTop, Prepared F q m p t a D d := by
  have ht : Tendsto (fun d : ℕ => d-t) atTop atTop := tendsto_sub_atTop_nat t
  filter_upwards [ht.eventually (eventually_fits F p hh hm hq D),eventually_ge_atTop t]
    with d hd he
  exact ⟨hd.1,by rw [scale_grid p (d-t) t hh ha,Nat.sub_add_cancel he]; rfl⟩

theorem Prepared.word (h : Prepared F q m p t a D d)
    (U : Values n (J → Mass F q)) (H : (↥D → J) → Jet ℂ n) (r : Room F q η γ)
    (Q : Probes n F q) :
    Displays η r.fit.one r.upper U Q (scale F (p*(d-t))).val D (fun z => H (D.restrict z))
      (gridWord U D H r p t d) := by
  rw [gridWord_eq U D H r p d t h.fits]
  have he : OnGrid D (square r.upper D (p*(d-t)) h.fits) (scale F (p*(d-t))).val :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  exact Displays.of_panel he H (fun _ => rfl)

variable (hp : Full.Chart η P R) (g₀ : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (hq₀ : 0 < q)
    {s₀ : Fin k → Site} {Y : Fin k → Finset Site} {c₀ : Fin k → ℝ} {i : Site}

include hp g₀ hr hq₀ in
theorem Prepared.sample (h : Prepared F q m p t a D d)
    (H : (↥D → J) → Jet ℂ n) (r : Room F q η γ)
    (W : Window F q u k S a) (hi : Local.Grid.point (pitch m d) i ∈ S)
    (hd : GridLaw F (W.zoom.val*pitch m d))
    (hc : ∀ j, W.center j = (W.zoom.val*pitch m d) • embed (s₀ j))
    (hs : ∀ j, (W.scale j).val * c₀ j = W.zoom.val*pitch m d)
    (he : UnionOf s₀ Y X)
    (b : Fin k → (Site → J) → Jet ℂ n) (w : Fin k → Values n (Mass F q))
    (hw : ∀ j, Displays η r.fit.one r.upper U Q (c₀ j) (Y j) (b j) (w j)) :
    Displays η r.fit.one r.upper U P (W.zoom.val*pitch m d)
      (X ∪ StatisticalMechanics.move i D)
      (fun z => translated H i z * ∏ j, b j (fun v => z (s₀ j + v)))
      (sampleAt U D H r p t W w (width m) d i) := by
  rw [sampleAt,← show pitch m d = ((width m:ℝ)^d)⁻¹ from rfl,onRegion_apply _ _ hi,Local.Point.pointMap_apply]
  let y : S := ⟨_,hi⟩
  refine adjacent hp g₀ hr hq₀ (A := W.layout y) hd ?_ ?_ ?_ ?_ he b w hw (h.word U H r Q)
  · rw [W.head]
    exact smul_smul W.zoom.val (pitch m d) (embed i)
  · rw [W.aperture,mul_assoc,h.step]
  · exact fun j => (W.tail y j).trans (hc j)
  intro j
  rw [W.fixed,hs]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
