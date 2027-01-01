module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Pair

/-! Transport arbitrary tests through a tilted posterior. Only the tilt needs to be invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity

open Finset PowerSeries Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Meet.Taylor (table kernel)
open Reverse (Test)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n s : ℕ} {K : Channel (width m) A} {q z : Letters A} {β : Group3 →* Equiv.Perm A}
    {H : Update.Layers A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}
    {F : Reverse.Row A s}

theorem carried_mean (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hK : Respects β K) (hs : Symmetric β q) (s : ℕ) (a : Group3)
    (f : Word A (combine s m) → ℝ) (y : Word A s) :
    let P := table q hq (box (combine s m))
    let L := kernel (Meet.Terminal.support hc s)
    (P.posterior L (carryWord β a s y)).mean f =
      (P.posterior L y).mean (f ∘ carryWord β a (combine s m)) := by
  intro P L
  have hp (x) : P.mass (carryWord β a (combine s m) x) = P.mass x := hs.mass _ _ _
  have ht (x) : (L (carryWord β a (combine s m) x)).mass (carryWord β a s y) =
      (L x).mass y := Update.kernel_carry hc hK hs s a x y
  have he : (P.bind L).mass (carryWord β a s y) = (P.bind L).mass y := by
    rw [Law.bind_mass,Law.bind_mass,Law.mean,Law.mean]
    symm
    refine Fintype.sum_equiv (carryWord β a (combine s m)) _ _ fun x => ?_
    simp only [hp,ht]
  apply mul_left_cancel₀ ((P.bind L).positive (carryWord β a s y)).ne'
  rw [Law.posterior_mean,he,Law.posterior_mean,Law.mean,Law.mean]
  symm
  refine Fintype.sum_equiv (carryWord β a (combine s m)) _ _ fun x => ?_
  simp only [hp,ht,Function.comp_apply]

theorem posterior (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hK : Respects β K) (hs : Symmetric β q) (h : Update.Invariant β H)
    (s n : ℕ) (a : Group3) (f : Test A s) :
    Update.posterior hc hq s n H (f ∘ carryWord β a s) =
      Update.posterior hc hq s n H f ∘ carryWord β a s := by
  let P := table q hq (box (combine s m))
  let L := kernel (Meet.Terminal.support hc s)
  let E := energy H (combine s m)
  funext y
  have he (g : Word A (combine s m) → ℝ) :
      Meet.Taylor.series (P.posterior L (carryWord β a s y)) E g =
      Meet.Taylor.series (P.posterior L y) E (g ∘ carryWord β a (combine s m)) := by
    ext i
    rw [Meet.Taylor.series_coeff,Meet.Taylor.series_coeff]
    have hz := carried_mean hc hq hK hs s a (fun x => g x * (E x ^ i / i.factorial)) y
    simpa only [P,L,E,Function.comp_def,h.energy_carry] using hz
  rw [Function.comp_apply,Update.posterior_coeff,Update.posterior_coeff,
    Meet.Taylor.response,Meet.Taylor.response,Meet.Taylor.partition,Meet.Taylor.partition]
  symm
  exact congrArg (coeff n) (congrArg₂ (fun r z : PowerSeries ℝ => r*z⁻¹)
    (he (fun x => f (extract (le_combine s m) x))) (he 1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity
end
