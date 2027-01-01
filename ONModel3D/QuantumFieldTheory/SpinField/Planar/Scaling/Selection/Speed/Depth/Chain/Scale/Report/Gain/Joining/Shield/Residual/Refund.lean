module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Vacuum

/-! Use one paid reversal for every observed sign. The empty marked input is the vacuum of the measured series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset hiding expect
open scoped Classical
open Network Network.Flow
open Real (exp)
open Filter
open Activation.Record (ceiling)
open Translation.Packet (capacity)
open Translation.Reversal (tariff)
variable {θ : Wide} {a y χ b R H L κ t : ℝ} {m n d : ℕ}

open Acceleration.Register (Geometry)
open Translation.Reversal (Bill feeAt)
open Physical.Stationary.Measured (Resolved)
open Activation.Record (Reading series vacuum panel)
open Scaling.Selection.Letter.Period.Magnetic (N)

variable {A : Type} [MeasurableSpace A]
    {Z : Translation.Tilt A} {U : ℕ → Finset Site} {N₀ : ℕ} {M : Finset Site}
    {g f : Finset Site → ℂ} {c D r u δ x z : ℝ}

theorem refund (h : Bill m H U N₀ Z M t g f (feeAt L D) κ
      (tariff m H L κ*‖(t:ℂ)‖) (gross θ a χ b t n) y)
    (geo : Geometry m H r u δ) (hy : 1 ≤ y) (hm : M.card ≤ n)
    (hr : 0 ≤ R) (hs : y*R ≤ 1) (ha : 0 ≤ a)
    (hb : 2*b*|t| ≤ R) (hv : 2*capacity H*(tariff m H L κ*‖(t:ℂ)‖) ≤ R)
    (hx : x = (Translation.Reversal.evaluate (t:ℂ) f Z.zone / Translation.Reversal.evaluate (t:ℂ) g Z.zone).re) (hz : z = (f ∅).re) :
    Resolved x z (ceiling θ) R n a χ y d :=
  h.resolved geo hy (gross_nonneg ha) hm hv hs (gross_le ha hr hb) hx hz

variable {W : Finset Site → Type} [∀ i, MeasurableSpace (W i)]
    {T : ∀ i, Reading (W i)} {Q : ∀ i, ℕ → N (W i)} {w : W ∅}

theorem vacuum_reading (h₀ : Q ∅ 0 = vacuum θ w) (hq : ∀ i, Q ∅ (i+1) = 0)
    (he : f = panel T θ Q t) :
    series (T ∅) θ (vacuum θ w) t = (f ∅).re := by
  rw [he,Activation.Record.empty_re h₀ hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
