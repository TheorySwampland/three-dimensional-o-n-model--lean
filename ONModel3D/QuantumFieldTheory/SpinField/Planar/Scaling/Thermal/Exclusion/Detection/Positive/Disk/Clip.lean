module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Identify

/-! The true magnetic disintegration preserves the norm of the
pointwise positive part, including inside the Haar fibers. -/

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

namespace Split

open Cross.Plane (State)
open scoped NNReal

variable (S : Mask h)

theorem clip_lipschitz : LipschitzWith 1 (Lp.posPart : Space S → Space S) :=
  Lp.lipschitzWith_pos_part.lipschitzWith_compLp (max_eq_right le_rfl)

theorem clip_zero : Lp.posPart (0 : Space S) = 0 :=
  LipschitzWith.compLp_zero _ _

def clip : Field S → Field S :=
  (clip_lipschitz S).compLp (clip_zero S)

theorem clip_continuous : Continuous (clip S) :=
  LipschitzWith.continuous_compLp _ _

theorem clip_ae (v : Field S) : ⇑(clip S v) =ᵐ[law S] fun p => Lp.posPart (v p) :=
  LipschitzWith.coeFn_compLp _ _ _

theorem clip_profile (F : Observable) :
    clip S (profile S F) = profile S (plus F) := by
  apply Lp.ext
  filter_upwards [clip_ae S (profile S F),profile_ae S F,profile_ae S (plus F)] with p ht hf hg
  rw [ht,hf,hg]
  apply Lp.ext
  let a := density S p
  let f := radial S F p
  let g := radial S (plus F) p
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have he (t : Test (Core S)) : ⇑(lift t) =ᵐ[prior (Core S)] t := ContinuousMap.coeFn_toLp _ _
  filter_upwards [Lp.coeFn_posPart (a • lift f),Lp.coeFn_smul a (lift f),
    Lp.coeFn_smul a (lift g),he f,he g] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,h₅,smul_eq_mul,smul_eq_mul]
  change max (a*f x) 0 = a * max (f x) 0
  rw [mul_max_of_nonneg _ _ ha,mul_zero]

theorem clip_norm (hh : 1 ≤ h) (x : State) :
    ‖clip S (rim S hh x)‖ = ‖Lp.posPart (Cross.Plane.embed x)‖ := by
  refine (dense_trials h).induction_on
    (p := fun z => ‖clip S (rim S hh z)‖ = ‖Lp.posPart (Cross.Plane.embed z)‖) x
    (isClosed_eq ((clip_continuous S).comp (rim S hh).continuous).norm
      (Lp.continuous_posPart.comp Cross.Plane.embed.continuous).norm) fun G => ?_
  rw [identify S hh G.property,clip_profile,← identify S hh (plus_on G.property),
    trial_plus G.property,LinearIsometry.norm_map,LinearIsometry.norm_map]

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
