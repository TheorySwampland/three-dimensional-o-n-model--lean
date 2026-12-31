module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Trade

/-! After recentering, summing the scheduled changes leaves the two endpoint observations of the stage. -/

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

def scheduledLinear (p : Law (Word X N)) (α : X → M) (γ : X → C)
    (μ : Schedule) (v : Site) (d : ℕ) (E : Word X N → ℝ) :
    (Word X N → ℝ) →ₗ[ℝ] (Word X N → ℝ) :=
  (μ.sweep (box N) v).comp
    (LinearMap.pi fun S => responseLinear p (chart (branch α γ S)) d E)

theorem scheduled_bulk (p : Law (Word X N)) (α : X → M) (γ : X → C)
    (μ : Schedule) (v : Site) (d : ℕ) (E : Word X N → ℝ) (a : ℕ) (f : Word X s → ℝ) :
    scheduled p α γ μ v d E (bulk a f) =
      fun x => ∑ z ∈ box a, scheduled p α γ μ v d E (placed f N z) x := by
  have he : (bulk a f : Word X N → ℝ) = ∑ z ∈ box a, placed f N z :=
    funext fun _ => (Finset.sum_apply ..).symm
  rw [he]
  exact (map_sum (scheduledLinear p α γ μ v d E) (placed f N) (box a)).trans
    (funext fun _ => Finset.sum_apply ..)

theorem Tilt.scheduled_increment [Nonempty X] (he : Tilt P a w E f)
    (h : FrameAt P p y hq k d s l a w N) (hh : Homogeneous q)
    (hb : ActiveBand P (p N) α γ k d s) (hx : (Fintype.card X:ℝ) ≤ P.H) (μ : Schedule) :
    Turn P hh hq k N (24*(d+1)+10)
      (predictor (p N) y hq (scheduled (p N) α γ μ 0 d E E) -
        predictor (p N) y hq (fun x =>
          Fibre.response (p N) (terminal γ) d E (placed f N 0) x -
          Fibre.response (p N) (terminal α) d E (placed f N 0) x)) := by
  have ht := he.scheduled_trade h hh hb hx μ
  have hl : (fun x => ∑ v ∈ box N, scheduled (p N) α γ μ v d E (placed f N 0) x) =
      fun x => Fibre.response (p N) (terminal γ) d E (placed f N 0) x -
        Fibre.response (p N) (terminal α) d E (placed f N 0) x :=
    funext (branch_telescope _ _ _ _ _ _ _)
  rw [← scheduled_bulk,hl] at ht
  obtain ⟨G,hG,hg,hE⟩ := he.split
  have hd := he.scheduled_outer h hb hx μ (Z := G)
    (fun x => (hg x).trans (P.pow_mono (by decide))) (hG.lower h.layout.levels.2.2.2.2.1)
  have hi : Moment (p N) k (P.err (24*(d+1)+4)) (fun x =>
      scheduled (p N) α γ μ 0 d E E x - scheduled (p N) α γ μ 0 d E (bulk a f) x) := by
    let L := scheduledLinear (p N) α γ μ 0 d E
    change Moment _ _ _ (L E - L (bulk a f))
    rw [← map_sub,show E - bulk a f = G by rw [hE,add_sub_cancel_left]]
    exact hd
  exact (((h.send N).turn_direct (hh := hh) h.layout.order hi).chain ht h.layout.order).relax
    (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
