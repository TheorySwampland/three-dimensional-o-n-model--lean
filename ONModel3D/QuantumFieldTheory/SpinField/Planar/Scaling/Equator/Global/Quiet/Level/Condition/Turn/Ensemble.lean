module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Field.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Turn

/-! The free finite-volume field law, continued by independent Haar
spins. Reading an isolated spin of zero field has zero entropy cost,
even when other spins have already been read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn

open MeasureTheory StatisticalMechanics Finset
open LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (Config Weight haar reference_eq mean_inter)
open Current.Twist (action graph continuous_action)
open LeeYang (partition partition_pos)
open scoped ENNReal

variable {Λ S : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ}

def ensemble (w : Weight) : ProbabilityMeasure Config :=
  ⟨haar.withDensity (fun σ => ENNReal.ofReal (w.f σ)),by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (Equator.Prior.Volume.integrable w.continuous haar) (.of_forall fun σ => (w.pos σ).le),
      w.one,ENNReal.ofReal_one]⟩

theorem ensemble_fits (w : Weight) (S : Finset Site) : w.Fits (ensemble w) S := by
  intro E hE
  have hm := (continuous_read (N := 2) S).measurable hE
  rw [measureReal_def,ensemble]
  change (haar.withDensity (fun σ => ENNReal.ofReal (w.f σ)) _).toReal = _
  rw [withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal
    (Equator.Prior.Volume.integrable w.continuous haar).integrableOn
    (.of_forall fun σ => (w.pos σ).le),ENNReal.toReal_ofReal (integral_nonneg fun σ => (w.pos σ).le)]

def tilted (f : ↥Λ → ℝ) : Weight where
  f σ := Real.exp (action Λ f (read Λ σ)) / partition (action Λ f)
  continuous := (Real.continuous_exp.comp ((continuous_action f).comp (continuous_read _))).div_const _
  pos _ := div_pos (Real.exp_pos _) (partition_pos (continuous_action f))
  one := by
    have h := integral_map (μ := haar) (continuous_read (N := 2) Λ).measurable.aemeasurable
      (f := fun η => Real.exp (action Λ f η)) (Real.continuous_exp.comp (continuous_action f)).aestronglyMeasurable
    rw [reference_eq] at h
    rw [integral_div,← h]
    exact div_self (partition_pos (continuous_action f)).ne'

theorem integral_tilted (f : ↥Λ → ℝ) {F : Pattern 2 Λ → ℝ} (hf : Measurable F) :
    (∫ σ, F (read Λ σ) ∂(ensemble (tilted f)).toMeasure) = LeeYang.mean (action Λ f) F := by
  have h := integral_map (μ := haar) (continuous_read (N := 2) Λ).measurable.aemeasurable
    (f := fun η => F η * Real.exp (action Λ f η))
    (hf.mul (Real.continuous_exp.comp (continuous_action f)).measurable).aestronglyMeasurable
  rw [reference_eq] at h
  change (∫ σ, F (read Λ σ) ∂haar.withDensity (fun τ => ENNReal.ofReal ((tilted f).f τ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (tilted f).continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal ((tilted f).pos _).le,smul_eq_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => mul_comm _ _)) ?_
  simp only [tilted,← mul_div_assoc,integral_div]
  exact congrArg (· / _) h.symm

theorem tilted_depends (hi : Isolated o f) :
    DependsOn (tilted f).f (↑(Λ.erase o.val) : Set Site) := by
  intro σ τ h
  have hs (i : ↥Λ) (he : i ≠ o) : read Λ σ i = read Λ τ i :=
    h i.val (mem_erase.mpr ⟨mt Subtype.ext he,i.property⟩)
  apply congrArg (fun x => Real.exp x / partition (action Λ f))
  simp only [action,Stiffness.Slab.act,LayerBridge.Capacity.exchange,LeeYang.projection]
  refine congrArg₂ (· + ·) (sum_congr rfl fun e _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [hs _ (hi.left e),hs _ (hi.right e)]
  by_cases he : i = o
  · rw [he,hi.zero,zero_mul,zero_mul]
  rw [hs i he]

theorem entropy_insert (hi : Isolated o f) (S : Finset Site) :
    Equator.Prior.entropy (ensemble (tilted f)) (insert o.val S) =
      Equator.Prior.entropy (ensemble (tilted f)) S := by
  have hs : insert o.val S ∩ Λ.erase o.val = S ∩ Λ.erase o.val := by
    ext i
    by_cases h : i = o.val <;> simp [h]
  have hd : (tilted f).dens (insert o.val S) = (tilted f).dens S := by
    rw [Weight.dens,Weight.dens,mean_inter (tilted_depends hi) (insert o.val S),
      mean_inter (tilted_depends hi) S,hs]
  rw [(ensemble_fits _ _).entropy,(ensemble_fits _ S).entropy,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn
end
