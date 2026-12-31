module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Trade

/-! On the exterior the changed central report is immaterial. At the center a change beyond the smaller panel is immaterial as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
open Meet.Taylor (table)
open MeasureTheory Reference
variable [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {b c : Site → X → B} {u : Site}
    {E F G Z : Word X N → ℝ} {w : ℕ}
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
variable {U V : Word X a → ℝ} {hh : Homogeneous q}
    {v : Site} {W : Word X N → ℝ}

open StatisticalMechanics (mem_move)
variable {M C : Type} {α : X → M} {γ : X → C} {μ : Schedule}

theorem Tilt.scheduled_outer [Nonempty X] (he : Tilt P a w E f)
    (h : FrameAt P p y hq k d s l a w N)
    (hb : ActiveBand P (p N) α γ k d s) (hx : (Fintype.card X:ℝ) ≤ P.H)
    (μ : Schedule) (hz : ∀ x, |Z x| ≤ P.H^12) (hZ : Outside (7*Ring.radius (4*s) d) Z) :
    Moment (p N) k (P.err (24*(d+1)+4)) (scheduled (p N) α γ μ 0 d E Z) := by
  have h₀ : (0:Site) ∈ box N := Critical.mem_box_norm.mpr (by simp)
  refine μ.sweep_small h₀ fun S => ?_
  refine (he.plain h.layout).adjust h.layout.order h.layout.price
    (BarrierBand.weaker (hb S) le_rfl (by omega))
    (BarrierBand.weaker (hb (insert 0 S)) le_rfl (by omega))
    hx (v := ⟨0,h₀⟩) (Critical.mem_box_norm.mpr (by simp)) ?_ hz hZ
  intro i hi x z
  have hne : i ≠ 0 := hi
  simp only [branch,mem_insert,hne,false_or]

theorem Tilt.scheduled_home (he : Tilt P a w E f)
    (h : FrameAt P p y hq k d s l a w N)
    (hb : ActiveBand P (p N) α γ k d s) (S T : Finset Site)
    (hm : ∀ i ∈ box l, i ∈ S ↔ i ∈ T) :
    Moment (p N) k (P.err (24*(d+1)+4)) (fun x =>
      expect (p N) (terminal y)
        (Fibre.response (p N) (chart (branch α γ S)) d E (placed f N 0)) x -
      expect (p l) (terminal y) (reconstructed (p l) (branch α γ T) f (4*s) d 0 (placed f l 0))
        (crop h.layout.home_move x)) := by
  have hv := ViewMatch.branch α γ (z := 0) (n := l) (S := S) (T := T)
    (fun i hi => by rw [zero_add]; exact hm i hi)
  obtain ⟨_,hs,_,_,h₁,h₂,_⟩ := h.layout.levels
  obtain ⟨Y,hY,hy,hE⟩ := he.split
  have ht := (h.home (hb S) hv).unmarked (by omega : s ≤ 4*s/4) h.layout.room h₂
    (f := f) (fun x => (he.cell x).trans (P.pow_mono (by decide)))
    (placed_bound (g := f) (P.pow_pos 12).le
      (fun x => (he.cell x).trans (P.pow_mono (by decide))) l 0)
    (central_read f) (fun x => (hy x).trans (P.pow_mono (by decide))) (hY.lower h₁)
  have hz : StatisticalMechanics.move 0 (box s) ⊆ box l := by
    rw [Tier.move_zero]
    exact box_subset (by omega)
  rw [placed_crop _ hz,add_zero,← hE] at ht
  exact ht

theorem Tilt.scheduled_remote (he : Tilt P a w E f)
    (h : FrameAt P p y hq k d s l a w N)
    (hb : ActiveBand P (p N) α γ k d s) (μ : Schedule) (hv : v ∈ box N) (hl : v ∉ box l) :
    Moment (p N) k (P.err (24*(d+1)+5))
      (expect (p N) (terminal y) (scheduled (p N) α γ μ v d E (placed f N 0))) := by
  rw [scheduled,μ.sweep_expect hv]
  refine μ.sweep_small hv fun S => ?_
  have hm (i) (hi : i ∈ box l) : i ∈ insert v S ↔ i ∈ S :=
    mem_insert.trans (or_iff_right (fun e => hl (e ▸ hi)))
  have ht := he.scheduled_home h hb S S (fun _ _ => Iff.rfl)
  have hu := he.scheduled_home h hb (insert v S) S hm
  exact (ht.chain hu.reverse h.layout.order).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
