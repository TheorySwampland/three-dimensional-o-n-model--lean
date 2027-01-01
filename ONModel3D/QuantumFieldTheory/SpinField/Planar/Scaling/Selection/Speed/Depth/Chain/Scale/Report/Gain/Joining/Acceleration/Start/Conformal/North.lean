module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Transform

/-! Transfer a weighted reading to the reference chart and then compare two charts through it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open Spherical
open Spherical.Atlas (change north north_norm openDomain factorAt)
open Spherical.Mixed (scale compose scale_compose)
open Selection.Letter.Period.Magnetic.Short (Cloud)
open Planar.Recovery.Letter.Restart.Symmetry (Signed point)
open QFTInfra.Foundation (Point)
open UniqueCFT (specialMap specialDenom sqLength)
open UniqueCFT.Kelvin (inv inv_inv)
open Finset Filter
open scoped Topology

variable {q : ℕ} {J : Type} [CommRing J] {K : Cloud q → J} {C : Fin q → ℝ → J}
    {x : Cloud q} {z z' : Atlas.Space}

namespace Rule

variable (h : Rule K C)
include h

theorem north_chart (hz : ‖z‖ = 1) (hx : Function.Injective x)
    (ht : ∀ i, x i ∈ openDomain z north) :
    (∏ i, C i (scale z north (x i)).val) * K (change z north ∘ x) = K x := by
  by_cases hn : z = north
  · subst z
    have he (i) : (scale north north (x i)).val = 1 := by
      change Atlas.unit _ / Atlas.unit _ = 1
      rw [Mixed.change_self,div_self (Atlas.unit_pos _).ne']
    rw [show change north north ∘ x = x from funext fun _ => Mixed.change_self ..]
    simp only [he,h.one,prod_const_one,one_mul]
  let y := fun i => x i + -Atlas.pole z
  let d : Critical.Spacing := ⟨Atlas.modulus z,Atlas.modulus_pos z⟩
  have hy : Function.Injective y := fun _ _ he => hx (add_right_cancel he)
  have ha (i) : y i ≠ 0 := sub_ne_zero.mpr (Atlas.pole_avoid hz hn (ht i))
  have hv : Function.Injective (inv ∘ y) :=
    (show Function.LeftInverse inv inv from inv_inv).injective.comp hy
  have hw : Function.Injective (d.val • (inv ∘ y)) :=
    fun _ _ he => hv (smul_right_injective _ d.property.ne' he)
  have he : change z north ∘ x = fun i => (d.val • (inv ∘ y)) i + Atlas.pole z :=
    funext fun i => Atlas.pole_change hz hn (ht i)
  have hf (i) : C i (scale z north (x i)).val = C i (factorAt (y i)) * C i d.val := by
    rw [← h.mul _ _ _ (Atlas.factorAt_pos (ha i)) d.property,mul_comm (factorAt (y i))]
    exact congrArg (C i) (Atlas.quotient_eq hz hn (ht i)).symm
  simp only [he,hf,prod_mul_distrib,mul_assoc,h.shift hw,h.dilation hv d,h.invert hy ha]
  exact h.shift hx _

theorem across (hz : ‖z‖ = 1) (hw : ‖z'‖ = 1) (hx : Function.Injective x)
    (ha : ∀ i, x i ∈ openDomain z z') (ht : ∀ i, x i ∈ openDomain z north) :
    (∏ i, C i (scale z z' (x i)).val) * K (change z z' ∘ x) = K x := by
  have hy := Mixed.Magnetic.injective hz hw hx ha
  have hu (i) : (change z z' ∘ x) i ∈ openDomain z' north := by
    change Atlas.chart z' (change z z' (x i)) ≠ -north
    rw [Atlas.chart_change hz hw (ha i)]
    exact ht i
  have hc : change z' north ∘ change z z' ∘ x = change z north ∘ x :=
    funext fun i => compose hz hw (ha i) north
  rw [← h.north_chart hw hy hu,hc,← mul_assoc,← prod_mul_distrib]
  refine Eq.trans ?_ (h.north_chart hz hx ht)
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  rw [mul_comm,← h.mul _ _ _ (scale _ _ _).property (scale _ _ _).property]
  exact congrArg (C i) (congrArg Subtype.val (scale_compose hz hw (ha i) north))

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
