module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Valid

/-! The centered mixed update respects the actual cubic and signed alphabet actions in both variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Form Pair extract update)
open Actual.Update.Ring (Step)
open Actual.Reverse (Row)
open Meet.Reading (positive Hilbert)
open Meet.Green (discount discount_pos)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Meet.Taylor (table kernel)
open Actual.Update (Invariant posterior_carry)
open PowerSeries

variable [Nonempty A] {β : Group3 →* Equiv.Perm A}
    {H V : Layers A} (hK : Respects β K) (hs : Symmetric β q)

include hK hs in
theorem mixed_carry (h : Invariant β H) (hv : Invariant β V)
    (s d : ℕ) (a : Group3) (y : Word A s) :
    mixed hc hq s d H V (carryWord β a s y) = mixed hc hq s d H V y := by
  let P := table q hq (box (combine s m))
  let L := kernel (Meet.Terminal.support hc s)
  let E := energy H (combine s m)
  have he (F : Word A (combine s m) → ℝ)
      (hF : ∀ x, F (carryWord β a (combine s m) x) = F x) :
      Meet.Taylor.series (P.posterior L (carryWord β a s y)) E F =
        Meet.Taylor.series (P.posterior L y) E F := by
    ext i
    rw [Meet.Taylor.series_coeff,Meet.Taylor.series_coeff]
    exact posterior_carry hc hq hK hs s a (fun x => F x * (E x ^ i / i.factorial))
      (fun x => by simp only [E,hF,h.energy_carry]) y
  have hb (z : Word A s) :
      mixed hc hq s d H V z =
        coeff d (Meet.Taylor.response (P.posterior L z) E (central m s V)) :=
    Meet.Coefficient.backward_apply _ _ _ _ _ _
  rw [hb,hb,Meet.Taylor.response,Meet.Taylor.response,Meet.Taylor.partition,Meet.Taylor.partition]
  exact congrArg (coeff d) (congrArg₂ (fun r z : PowerSeries ℝ => r*z⁻¹)
    (he _ (hv.central_carry m s a)) (he 1 (fun _ => rfl)))

include hK hs in
theorem forward_valid (h : Invariant β H) (hv : Invariant β V) (z : Letters A) (d : ℕ) :
    Actual.Jet.Valid β z (forward hc hq z d H V) :=
  Actual.Jet.valid_center _ (Actual.Update.Field.increment_carry
    (fun s => mixed_carry hc hq hK hs h hv s d))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
