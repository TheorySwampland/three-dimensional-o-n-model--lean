module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the accuracy in terms of a coarse exponential cost and the requested moment order. The resulting forecast has a unit-radius bound in the reference scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Survey (thickness extentBox)
open Layout (smallBox budget outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j d b t r L k : ℕ} {K : Channel (width m) A} {p : Site}
    {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {M N Z γ δ η ε : ℝ}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "W" => StateSpace A m j
local notation "Outside" => (Layout.outer m j d p : Set Site)ᶜ
variable {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J} {Q : Model (↥(box (extentBox m j)) → A)}
    {f : Fin 2 → I → Direction} {hc : Meet.Mixing.Interior K}

open Stress.Fixed.Construction.Mesh.Root
open NonGaussian (betaChi)
open Chain.Scale.Report.Gain (Flips)
open Recovery.Letter (Sensor)
open TreeJet.Elevation (height)
open Real

variable
    {w : Price ν m ε} {n : ℕ} {h : Position m j d p}
local notation "O" => Report A m j d p
local notation "E" => action β R.2

def precision (ε U : ℝ) (n : ℕ) := ε + ((2*n+2:ℕ):ℝ)*U

theorem restored_error (ε Z : ℝ) (n j : ℕ) :
    exp (ε*j) * exp (-(precision ε Z n)*j) = loss (exp (Z*j)) n := by
  rw [precision,loss,← exp_natCast_mul,← exp_neg,← exp_add]
  congr 1
  ring

theorem restored_price {z u H : ℝ} (hu : 0 < u) (hz : z ≤ exp (ε*j)*H*u) :
    exp (ε*j) * (exp (2*ε*j)*z/u) ≤ exp (ε*j)^4*H := by
  have he : exp (2*ε*j) = exp (ε*j)^2 := by
    rw [mul_assoc,two_mul,Real.exp_add,sq]
  rw [he,← mul_div_assoc,div_le_iff₀ hu]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
    (exp_pos _).le).trans_eq (by ring)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

theorem Stage.refined {H U : ℝ}
    (a : Stage w hc β j k L (Arm.test ε k j) (exp (-(precision ε U n+10)*j)) Q)
    (ht : w.Late j M)
    {mark : Fin 2 → A → ℝ} (hf : Marked β mark)
    (hM : 1 ≤ M) (hs : ∀ i x, |mark i x| ≤ M)
    (h : Position m j d p)
    (hb : leg ν (d*width L) ≤ exp (ε*j)*H*leg ν L) :
    ∃ u : Fin 2 → Report A m j d p → Direction,
      Forecast h hc β Q k 1 (loss (exp (U*j)) n)
        (pointKernel A ⟨p,h.point⟩) (fun i x => C (mark i x)) u
        (exp (ε*j)^4*H) 1 := by
  have hi := Input.point hc β (p := p) (y := ⟨p,h.point⟩)
    (by rw [Subtype.coe_mk,sub_self,norm_zero]; positivity)
  obtain ⟨u,hu⟩ := a.forecast ht h hi (hf.source k) (zero_le_one.trans hM)
    (fun i x => by simpa only [testNorm,radius_C,realNorm_eq] using hs i x)
  exact ⟨u,hu.restore w.positive (restored_price (leg_pos w.growth.free _) hb)
    (restored_error ..).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
