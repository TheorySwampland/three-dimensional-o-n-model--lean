module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Observe

/-! Pointwise continuous square multipliers in the two levels of
the magnetic disintegration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

theorem coefficient (S : Mask h) (hh : 1 ≤ h) (G : readings) :
    ∀ᵐ p ∂Split.law S, ∀ᵐ x ∂prior (Core S),
      rim S hh (trial h G.val) p x = density S p * radial S G.val p x := by
  rw [Split.identify S hh G.property]
  filter_upwards [Split.profile_ae S G.val] with p he
  rw [he]
  have hf : ⇑(lift (radial S G.val p)) =ᵐ[prior (Core S)] radial S G.val p :=
    ContinuousMap.coeFn_toLp _ _
  filter_upwards [hf,Lp.coeFn_smul (density S p) (lift (radial S G.val p))] with x hx ht
  rw [ht,Pi.smul_apply,hx,smul_eq_mul]

theorem product_coefficient (S : Mask h) (hh : 1 ≤ h) (G : readings)
    (f : Test (Patch h)) :
    ∀ᵐ p ∂Split.law S, ∀ᵐ x ∂prior (Core S),
      rim S hh (trial h ((reading f).val * G.val)) p x =
        f ((separate S).symm (p.2,x)) * rim S hh (trial h G.val) p x := by
  let H : readings := ⟨(reading f).val * G.val,
    fun _ _ he => congrArg₂ (· * ·) ((reading f).property he) (G.property he)⟩
  filter_upwards [coefficient S hh H,coefficient S hh G] with p hh' hg
  filter_upwards [hh',hg] with x he ht
  change rim S hh (trial h H.val) p x = _
  rw [he,ht]
  let y := (separate S).symm (p.2,x)
  have hy : coord h (fillRegion (square h) p.1 y) = y := by
    funext i
    change fillRegion (square h) p.1 y i.val = _
    rw [fillRegion,dite_eq_left i.property]
  change density S p * (f (coord h (fillRegion (square h) p.1 y)) * radial S G.val p x) = _
  rw [hy,mul_left_comm]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
