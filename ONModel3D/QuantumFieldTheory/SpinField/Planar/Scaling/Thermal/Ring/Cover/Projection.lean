module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Volume
public import ONModel3D.StatisticalMechanics.CenterPlane.Projection

/-! The two single-cut weights on the true observed walls. The near
density is a finite Gibbs update. For the outer density use the same
bounded version of the conditional expectation as for the far charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open MeasureTheory StatisticalMechanics PhaseDiagram CenterPlane
open NonGaussian (betaChi)
open Stress.Fixed.Construction.WallGate
open scoped ENNReal

variable {B K n : ℕ} {p : Wall.Pair} {f : SpinConfiguration 2 → ℝ}

def density (E : Finset LatticeBond) : Wall.Observable :=
  ⟨Door.factor (XY.freeState betaChi) E, Door.continuous_factor _ _⟩

def innerDensity (p : Wall.Pair) (B K n : ℕ) : Wall.Observable :=
  Wall.predict p.A (density (first B K n))

def outerDensity (p : Wall.Pair) (B n : ℕ) (σ : SpinConfiguration 2) : ℝ :=
  let Y := density (second B n)
  max 0 (min ‖Y‖ ((Wall.vacuum[⇑Y | CenterPlane.observed 2 (Wall.rim p.D : Set Site)]) σ))

theorem inner_nonneg (p : Wall.Pair) (B K n : ℕ) (σ : SpinConfiguration 2) :
    0 ≤ innerDensity p B K n σ := by
  change 0 ≤ resample betaChi p.A (density (first B K n)) σ
  rw [← integral_updateLaw]
  exact integral_nonneg fun _ => (Door.factor_pos ..).le

theorem outer_nonneg (p : Wall.Pair) (B n : ℕ) (σ : SpinConfiguration 2) :
    0 ≤ outerDensity p B n σ := le_max_left ..

theorem inner_support (hg : Wall.Geometry p B K n) :
    DependsOn (innerDensity p B K n) (Wall.rim p.A : Set Site) := by
  have hd : DependsOn (density (first B K n)) (neighborhood p.A : Set Site) :=
    Door.factor_depends _ (first_ends hg)
  have he : ⇑(innerDensity p B K n) = Stress.Fixed.gibbsAverage p.A (density (first B K n)) := by
    funext σ
    exact (integral_updateLaw betaChi p.A σ _).symm
  rw [he]
  simpa only [Finset.union_self,Wall.rim] using
    Stress.Fixed.gibbsAverage_dependsOn (density _).continuous.measurable hd p.A

/-- The original near source plays no role in this exterior projection. -/
def auxiliary (hg : Wall.Geometry p B K n) : Wall.Pair :=
  { p with
    Y := density (second B n)
    far := (Door.factor_depends _ (second_ends hg)).mono
      (fun _ hx => Finset.disjoint_left.mp (outside hg).symm hx)
    far_nonneg := fun _ => (Door.factor_pos ..).le }

theorem outer_support (hg : Wall.Geometry p B K n) :
    DependsOn (outerDensity p B n) (Wall.rim p.D : Set Site) :=
  (auxiliary hg).back_depends

theorem inner_read (hf : Measurable f)
    (hd : DependsOn f (p.A : Set Site)ᶜ) (hi : Integrable f Wall.vacuum) :
    (∫ σ, innerDensity p B K n σ * f σ ∂Wall.vacuum) =
      ∫ σ, density (first B K n) σ * f σ ∂Wall.vacuum :=
  (Wall.pull (A := p.A) (density (first B K n)) hf hd hi).symm

private theorem weigh {w : SpinConfiguration 2 → ℝ} (hm : Measurable w) (hw : ∀ σ, 0 ≤ w σ)
    (F : SpinConfiguration 2 → ℝ) :
    (∫ σ, F σ ∂Wall.vacuum.withDensity (fun σ => ENNReal.ofReal (w σ))) =
      ∫ σ, F σ * w σ ∂Wall.vacuum := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hw _),mul_comm (w _)]

theorem outer_read (hg : Wall.Geometry p B K n) (hf : Measurable f)
    (hd : DependsOn f (p.D : Set Site)) :
    (∫ σ, f σ * outerDensity p B n σ ∂Wall.vacuum) =
      ∫ σ, f σ * density (second B n) σ ∂Wall.vacuum := by
  let a := auxiliary hg
  let μ := Wall.vacuum.withDensity (fun σ => ENNReal.ofReal (a.back σ))
  let ν := Wall.vacuum.withDensity (fun σ => ENNReal.ofReal (a.Y σ))
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal a.back_integrable.hasFiniteIntegral
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (Wall.integrable a.Y).hasFiniteIntegral
  have he : AgreesOn μ ν (p.D : Set Site) := by
    intro H hH
    unfold μ ν
    rw [weigh a.back_measurable a.back_nonneg,
      weigh a.Y.continuous.measurable a.far_nonneg]
    exact (a.pull_back hH).symm
  have h := integral_eq_of_agreesOn he (measurable_observed hf hd)
  unfold μ ν at h
  rw [weigh a.back_measurable a.back_nonneg,weigh a.Y.continuous.measurable a.far_nonneg] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
