module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Turn
import Mathlib.Tactic.Positivity

/-! The finite posterior tilt is invariant under simultaneous
permutation of the input and the observation. In particular its
central potential coefficient needs no further averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update

open Finset PowerSeries Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Meet.Taylor (table kernel)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {H : Layers A} (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hK : Respects β K) (hs : Symmetric β q)

include hK hs in
omit [MeasurableSingletonClass A] in
theorem kernel_carry (s : ℕ) (a : Group3)
    (x : Word A (combine s m)) (y : Word A s) :
    (kernel (Meet.Terminal.support hc s) (carryWord β a (combine s m) x)).mass
       (carryWord β a s y) = (kernel (Meet.Terminal.support hc s) x).mass y := by
  let z (i : Site) := if hi : i ∈ box (combine s m) then x ⟨i,hi⟩ else Classical.arbitrary A
  have he : (box (combine s m)).restrict z = x :=
    funext fun i => dite_eq_left i.property
  have hx := (hs.action hK).columns a⁻¹ s y z
  rw [hs.pattern hK a s y] at hx
  have hy := (hs.action hK).restrict_act a⁻¹ (combine s m) z
  rw [he,hs.pattern hK] at hy
  rw [← hy]
  conv_rhs => rw [← he]
  exact hx

include hK hs in
theorem posterior_carry (s : ℕ) (a : Group3)
    (F : Word A (combine s m) → ℝ)
    (hF : ∀ x, F (carryWord β a (combine s m) x) = F x) (y : Word A s) :
    let P := table q hq (box (combine s m))
    let L := kernel (Meet.Terminal.support hc s)
    (P.posterior L (carryWord β a s y)).mean F = (P.posterior L y).mean F := by
  intro P L
  have hp (x) : P.mass (carryWord β a (combine s m) x) = P.mass x := hs.mass _ _ _
  have ht (x) : (L (carryWord β a (combine s m) x)).mass (carryWord β a s y) =
      (L x).mass y := kernel_carry hc hK hs s a x y
  have he : (P.bind L).mass (carryWord β a s y) = (P.bind L).mass y := by
    rw [Law.bind_mass,Law.bind_mass,Law.mean,Law.mean]
    symm
    refine Fintype.sum_equiv (carryWord β a (combine s m)) _ _ fun x => ?_
    simp only [hp,ht]
  apply mul_left_cancel₀ ((P.bind L).positive (carryWord β a s y)).ne'
  rw [Law.posterior_mean,he,Law.posterior_mean,Law.mean,Law.mean]
  symm
  refine Fintype.sum_equiv (carryWord β a (combine s m)) _ _ fun x => ?_
  simp only [hp,ht,hF]

include hK hs in
theorem potential_carry (h : Invariant β H) (s k : ℕ) (a : Group3) (y : Word A s) :
    potential hc hq s k H (carryWord β a s y) = potential hc hq s k H y := by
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
  rw [potential_coeff,potential_coeff,Meet.Taylor.response,Meet.Taylor.response,Meet.Taylor.partition,
    Meet.Taylor.partition]
  exact congrArg (((k:ℝ)+1)⁻¹ * ·) (congrArg (coeff k)
    (congrArg₂ (fun r z : PowerSeries ℝ => r*z⁻¹) (he _ (h.central_carry m s a)) (he 1 (fun _ => rfl))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update
end
