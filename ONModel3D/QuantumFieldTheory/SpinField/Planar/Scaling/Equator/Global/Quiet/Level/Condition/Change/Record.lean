module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Change.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Change.Moment

/-! The tilt of a spin law also tilts the entire table of white
reports by the same likelihood. Its relative entropy and exponential
moments only involve the original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory StatisticalMechanics
open Equator.Window.Ramp
open White (Sample noise record measurable_record spin_law spin_integral)
open scoped ENNReal

variable {μ ν ρ : Channel.State} {X : ℝ} {U I S E P J : Finset Site}
    {Y : Panel} {v : Channel.Field → ℝ} {p q t A B C : ℝ}

theorem record_reweight (hv : Continuous v)
    (h : ρ.toMeasure = μ.toMeasure.withDensity (fun σ => ENNReal.ofReal (Real.exp (v σ))))
    (X : ℝ) : Reweight (White.law μ X) (White.law ρ X) (fun p => v p.1) where
  meas := hv.measurable.comp measurable_fst
  finite := (spin_law X ρ).integrable_comp_of_integrable
    (hv.integrable_of_hasCompactSupport (.of_compactSpace _))
  formula F hF := by
    have hm : Measurable (fun p : Sample => F p * Real.exp (v p.1)) :=
      hF.mul (hv.measurable.comp measurable_fst).exp
    have hw : Measurable (fun p : Sample => ENNReal.ofReal (Real.exp (v p.1))) :=
      (hv.measurable.comp measurable_fst).exp.ennreal_ofReal
    rw [White.law,White.law,integral_map (measurable_record X).aemeasurable
      hF.aestronglyMeasurable,integral_map (measurable_record X).aemeasurable
      hm.aestronglyMeasurable,h,prod_withDensity_left hv.measurable.exp.ennreal_ofReal,
      integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,mul_comm]
    rfl

open Equator.Window.Ramp.Budget.Centered (increment logDensity)
open UniqueCFT.Entropy (cmi)

theorem Exterior.moment (h : Exterior μ ν U I S E) (hv : Continuous v)
    (hw : ρ.toMeasure = μ.toMeasure.withDensity (fun σ => ENNReal.ofReal (Real.exp (v σ))))
    (hp : P ⊆ I) (hj : J ⊆ I) (hy : Y.support ⊆ I) (hd : Disjoint P E)
    (hpq : p.HolderConjugate q) (ht : 0 < t)
    (ha : (∫ z, max (increment ν X U J P S Y z) 0 ∂White.law μ X) ≤ A)
    (hi : Integrable (fun z => max (increment ν X U J P S Y z) 0 ^ p) (White.law μ X))
    (hb : (∫ z, max (increment ν X U J P S Y z) 0 ^ p ∂White.law μ X) ≤ B)
    (hc : (∫ σ, Real.exp ((2*q)*v σ) ∂μ.toMeasure) ≤ C) :
    cmi (White.H ρ X) (truth P) (truth J ∪ Y.read) (truth E) ≤
      t*A + (B+C)/t + ∫ σ, v σ ∂ρ.toMeasure := by
  have hm : Measurable (increment ν X U J P S Y) :=
    ((((White.measurable_density ..).log).add (White.measurable_density ..).log).sub
      (White.measurable_density ..).log).sub (White.measurable_density ..).log
  have hd' := record_reweight hv hw X
  have he : Continuous fun σ => Real.exp ((2*q)*v σ) := (continuous_const.mul hv).rexp
  have hk := (spin_law X μ).integrable_comp_of_integrable
    (he.integrable_of_hasCompactSupport (.of_compactSpace _))
  have h₀ := increment_integrable ρ ν X U J P S Y
  refine (h.compare hd' hp hj hy hd).trans (add_le_add ?_ (spin_integral X ρ hv.measurable).le)
  exact (integral_mono h₀ (h₀.sup (integrable_const (0:ℝ))) fun _ => le_max_left _ _).trans
    (hd'.moment (hm.max measurable_const) (fun _ => le_max_right _ _) hpq ht
      ((increment_integrable μ ν X U J P S Y).sup (integrable_const (0:ℝ))) ha hi hb hk
      ((spin_integral X μ he.measurable).trans_le hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
