module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Bulk

/-! Pass the same normalized occupation estimate to a free box,
a graph with distant identifications, and all translations of a periodic
cube. The price of the clock uses the local magnetic prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Jump (tile tile_subset tile_card tile_size)
open Diagonal (Local)
open NonGaussian.Qualification (amplitude)
open Weak (level)
open Arrival (place)

open Moment (Bulk WordBound)
open NonGaussian.Threshold (axial)
open PhaseDiagram.Threshold (Side Cube)

def Clock (ρ F U : ℝ) (m : ℕ) : Prop :=
  ∀ (β : Band) (t : ℕ), 1 ≤ t →
    Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t →
    ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {z : Site},
      0 ≤ q → q ≤ 1 → Bulk (XY.freeState β) G q P (tile t z) m →
      Timed G q P β z t 1 U

variable {ρ F U e : ℝ} {t L N m : ℕ} {β : Band} {w z : Site}

theorem Clock.free (h : Clock ρ F U m) (he : 0 < e)
    (ht : 1 ≤ t) (hr : Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t)
    (hL : 12 ≤ L) (hd : 24 * axial (XY.freeState β) (L*t) ≤ axial (XY.freeState β) (18*t))
    {q : ↥(box N) → ℝ} (hc : Linear.Clear q (w+z) (L*t)) :
    Timed (freeGraph (in_band β.property).1.le (box N)) q (place N w) β z t e
      (max U (U*e)) :=
  (h β t ht hr hc.nonneg hc.upper (free_bulk hL hd hc)).adjust (β := β) he
    (le_max_left ..) (le_max_right ..)

theorem Clock.identified (h : Clock ρ F U m) (he : 0 < e)
    (ht : 1 ≤ t) (hr : Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t)
    (hL : 12 ≤ L) (hd : 24 * axial (XY.freeState β) (L*t) ≤ axial (XY.freeState β) (18*t))
    {I : Type} [Fintype I] [DecidableEq I] {π : ↥(box N) → I} {q : I → ℝ}
    (hn : 0 ≤ q) (hu : q ≤ 1) (hc : Linear.Clear (q ∘ π) (w+z) (L*t))
    (hw : WordBound (XY.freeState β)
      (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π) q
      (π ∘ place N w) (tile t z) (2*m+8)) :
    Timed (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π) q
      (π ∘ place N w) β z t e (max U (U*e)) :=
  (h β t ht hr hn hu (bulk hL hd hc hw)).adjust (β := β) he (le_max_left ..) (le_max_right ..)

theorem Clock.periodic (h : Clock ρ F U m) (he : 0 < e)
    (ht : 1 ≤ t) (hr : Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F t)
    (hL : 12 ≤ L)
    (hd : 24 * axial (XY.freeState betaChi) (L*t) ≤ axial (XY.freeState betaChi) (18*t)) :
    ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (Region.place o z)) q →
      Timed (Region.graph P) q (Region.place o) betaChi z t e (max U (U*e)) := by
  filter_upwards [periodic_bulk hL hd m] with P hp o z q hq
  exact (h Label.critical t ht hr hq.1 hq.2.1 (hp o z q hq)).adjust (β := Label.critical) he
    (le_max_left ..) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
end
