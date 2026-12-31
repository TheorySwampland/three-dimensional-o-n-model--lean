module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Sheet
import Mathlib.Tactic.Positivity

/-! Retain the spatial constraint when deriving the uniform
estimates for the array of children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow Lag
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {h : Room F u η γ} {a n : ℕ}

open Letter.Period.Magnetic.Packing (Grid)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U H : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {δ C b D d P : ℝ} {l k : ℕ}
    {m : Panel h p H U} {L L₀ L₁ : U ≃L[ℝ] U}

local notation "E" => Mass F u

variable (w : Collar F u r δ a)

theorem spatial_flat (b₀ : ArrayData (Grid l) E U P b D d)
    (hp : 1 ≤ P) (hg : Lag.gain m a ≤ P) (hb : 0 < b)
    (hr : ((m.a*γ)⁻¹)^(a+n) = (b^d)⁻¹)
    (ht : ∀ j, b₀.A j = w.step m l n) (hq : ∀ j, b₀.Q j = m.Q) :
    ∃ d₀ : Data (Sheet Site E) (Sheet Site U), d₀.Bounds (P^2) b D d ∧
      d₀.J = repeatAlong id b₀.J ∧ (∀ j, d₀.A j = forward w m l n) ∧
      Sustains d₀ (flat Site E) (flat Site U) := by
  have he (j : ℕ) (x : E) : b₀.data.A j x = ∑ i : Grid l, single w m n i x := by
    change b₀.A j x = _
    rw [ht]
    exact w.step_apply x
  let t := (lattice l).tower (single w m n) b₀.data he
  refine ⟨t,(lattice l).bounds _ _ _ (one_le_pow₀ hp) hb
    (b₀.row 0).card (b₀.bounds hp hb) ?_,rfl,(fun _ => rfl),(lattice l).sustains _ _ _⟩
  intro j i x hx
  change b₀.Q j x = 0 at hx
  rw [hq] at hx
  have hu : P ≤ P^2 := by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans hp) hp
  exact Lag.residual w hb hr (hg.trans hu) x hx i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
