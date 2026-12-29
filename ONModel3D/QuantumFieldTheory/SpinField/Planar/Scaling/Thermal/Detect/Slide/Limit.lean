module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Definition

/-! Thermodynamic limit for finitely many deletion groups in a row. The
separate normalizations cancel from the ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian Filter Construction.WallGate
open scoped Topology
open XY.Current (internalBonds)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {Ω : Finset Site} {E : Finset LatticeBond}

private theorem sample_law (o : ↥Ω) (hf : Continuous F) :
    Twist.average (induced β o Ω) (sample Ω F) =
      ∫ σ, F σ ∂(Door.law β Ω).toMeasure := by
  have he (G : (↥Ω → Circle) → ℝ) :=
    (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding G
  change _ = ∫ σ, (⟨F,hf⟩ : C(SpinConfiguration 2,ℝ)) σ
    ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure
  rw [integral_volumeLaw,finiteExpectation,Twist.average,
    ← he (induced β o Ω),← he (fun z => sample Ω F z * induced β o Ω z)]
  simp only [induced_weight β o (Finset.Subset.refl Ω),sample,
    Homeomorph.symm_apply_apply]
  rfl

theorem average_cut (o : ↥Ω) (hE : E ⊆ internalBonds Ω) (hf : Continuous F) :
    Twist.average (Tube.weight β o (internalBonds Ω \ E)) (sample Ω F) =
      (∫ σ, F σ * Door.tilt β E σ ∂(Door.law β Ω).toMeasure) / Door.mass β (Door.law β Ω) E := by
  rw [← sample_law o (hf.fun_mul (Door.continuous_tilt E)),Door.mass_eq o hE,Twist.average,
    Twist.average,Door.total,Door.total,Tube.weight_internal,div_div_div_cancel_right₀
      (show (∫ z, induced β o Ω z ∂XY.product ↥Ω) ≠ 0 by
        rw [← Tube.weight_internal]; exact (Door.total_pos _ _).ne')]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun z => ?_))
  change _ = sample Ω F z * sample Ω (Door.tilt β E) z * induced β o Ω z
  rw [mul_assoc,Door.sample_cut o hE]

theorem tendsto_cut (hν : Row β ν) (E : Finset LatticeBond)
    (hf : Continuous F) :
    Tendsto (fun m => Twist.average (Tube.weight β (origin m)
      (internalBonds (box m) \ E)) (sample (box m) F)) atTop
      (𝓝 ((∫ σ, F σ * Door.tilt β E σ ∂ν.toMeasure) / Door.mass β ν E)) := by
  let G : C(SpinConfiguration 2,ℝ) := ⟨_,hf.fun_mul (Door.continuous_tilt (β := β) E)⟩
  have h := (ProbabilityMeasure.continuous_integral_continuousMap G).tendsto ν
  refine (((h.comp (Door.tendsto_law hν)).div (Door.tendsto_mass hν E)
    (Door.mass_pos ν E).ne')).congr' ?_
  filter_upwards [Door.eventually_internal E] with m hm
  exact (average_cut (origin m) hm hf).symm

variable {ι : Type} [Fintype ι] {D : ι → Finset LatticeBond}

/-- The common denominator is the mass of the union divided by the
product of the masses, and is at least one in the free state. -/
theorem denominator (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hν : Row β ν) :
    1 ≤ ∫ σ, ∏ i, Door.factor β ν (D i) σ ∂ν.toMeasure :=
  Door.one_le_integral_prod_factor hν hd

theorem normalized (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : Observable) :
    (∫ σ, F σ * (∏ i, Door.factor β ν (D i) σ) ∂ν.toMeasure) /
      (∫ σ, ∏ i, Door.factor β ν (D i) σ ∂ν.toMeasure) =
    (∫ σ, F σ * Door.tilt β (Finset.univ.biUnion D) σ ∂ν.toMeasure) /
      Door.mass β ν (Finset.univ.biUnion D) := by
  have hpos : (∏ i, Door.mass β ν (D i)) ≠ 0 :=
    (Finset.prod_pos fun _ _ => Door.mass_pos _ _).ne'
  rw [Door.integral_prod_factor ν hd]
  have hp (σ : SpinConfiguration 2) : (∏ i, Door.factor β ν (D i) σ) =
      Door.tilt β (Finset.univ.biUnion D) σ / ∏ i, Door.mass β ν (D i) := by
    simp only [Door.factor,Finset.prod_div_distrib,Door.prod_tilt hd,Door.mass]
  simp only [hp,← mul_div_assoc,integral_div,div_div_div_cancel_right₀ hpos]

theorem tendsto_average (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hν : Row β ν) (hf : Continuous F) :
    Tendsto (fun m => Twist.average (Tube.weight β (origin m)
      (internalBonds (box m) \ Finset.univ.biUnion D)) (sample (box m) F)) atTop
      (𝓝 ((∫ σ, F σ * (∏ i, Door.factor β ν (D i) σ) ∂ν.toMeasure) /
        (∫ σ, ∏ i, Door.factor β ν (D i) σ ∂ν.toMeasure))) := by
  rw [normalized hd]
  exact tendsto_cut hν _ hf

theorem normalized_abs_le (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hν : Row β ν) (F : Observable) :
    |(∫ σ, F σ * Door.tilt β (Finset.univ.biUnion D) σ ∂ν.toMeasure) /
      Door.mass β ν (Finset.univ.biUnion D)| ≤
    |∫ σ, F σ * (∏ i, Door.factor β ν (D i) σ) ∂ν.toMeasure| := by
  rw [← normalized hd,abs_div]
  exact div_le_self (abs_nonneg _) ((denominator hd hν).trans (le_abs_self _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide
end
