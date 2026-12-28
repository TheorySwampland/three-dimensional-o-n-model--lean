module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear

/-! Center a magnetic leg at the origin before inserting the shifted
scalar. The resulting reading depends on the relative offset alone,
while all other marked positions belong to the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian MeasureTheory Stress.Fixed Finset
open QFTInfra.Lattice.MaximalCorrelation renaming translate → recenter
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Construction.Displacement (origin_mem add_mem)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r h : ℕ}
    {X : Observable} {z : Site}

def leg (X : Observable) (z : Site) (c : Fin 2) : Observable :=
  fun σ => move z X σ * (σ 0).val c

theorem leg_bounded (hX : IsBoundedObservable X) (z : Site) (c : Fin 2) :
    IsBoundedObservable (leg X z c) :=
  (hX.translate z).mul (coordinate_bounded 0 c)

theorem leg_support (hs : DependsOn X (box r : Set Site)) (hz : z ∈ box h) (c : Fin 2) :
    DependsOn (leg X z c) (box (h+r) : Set Site) := by
  intro σ τ he
  have ht : X (recenter z σ) = X (recenter z τ) :=
    hs (fun i hi => he _ (add_mem hz hi))
  change X (recenter z σ) * (σ 0).val c = X (recenter z τ) * (τ 0).val c
  rw [ht,he _ (origin_mem _)]

variable (l : Fin n → Fin 2) (x : Fin n → Site) (j : Fin n)

def rest : Observable :=
  fun σ => ∏ i ∈ univ.erase j, (σ (x i - x j)).val (l i)

theorem rest_bounded : IsBoundedObservable (rest l x j) :=
  .of_continuous (continuous_finsetProd _ fun i _ =>
    (EuclideanSpace.proj (l i)).continuous.comp (StatisticalMechanics.PhaseDiagram.continuous_spin 2 (x i - x j)))

theorem rest_le_one (σ : SpinConfiguration 2) : |rest l x j σ| ≤ 1 := by
  rw [rest, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq (mem_sphere_zero_iff_norm.mp (σ _).property)

theorem rest_outside (hd : ∀ i, i ≠ j → x i - x j ∉ box r) :
    DependsOn (rest l x j) (box r : Set Site)ᶜ := by
  intro σ τ he
  exact prod_congr rfl fun i hi => by rw [he _ (hd i (ne_of_mem_erase hi))]

theorem leg_eq (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (z : Site) (b : ℝ) :
    moment ν l x X (x j + z) - b * spinMoment ν l x =
      ∫ σ, (leg X z (l j) σ - b * (σ 0).val (l j)) * rest l x j σ ∂ν.toMeasure := by
  have hi := (continuous_spinProduct l x).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hm : Measurable (fun σ => (leg X z (l j) σ - b * (σ 0).val (l j)) * rest l x j σ) :=
    ((leg_bounded hX z (l j)).1.sub
      (measurable_const.mul (coordinate_bounded 0 (l j)).1)).mul (rest_bounded l x j).1
  erw [moment, spinMoment, ← integral_const_mul, ← integral_sub
    (moment_integrable l x hν (hX.integrable ν) (x j + z)) (hi.const_mul b),
    ← integral_translate hν (x j) hm]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have ht : recenter z (recenter (x j) σ) = recenter (x j + z) σ := by
    funext y
    simp [recenter,add_assoc]
  have hr : rest l x j (recenter (x j) σ) =
      ∏ i ∈ univ.erase j, (σ (x i)).val (l i) := by
    refine prod_congr rfl fun i _ => ?_
    simp [recenter]
  dsimp only
  rw [hr, ← mul_prod_erase _ _ (mem_univ j)]
  change X (recenter (x j + z) σ) * _ - _ =
    (X (recenter z (recenter (x j) σ)) * (σ (x j + 0)).val (l j) -
      b * (σ (x j + 0)).val (l j)) * _
  rw [ht, add_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
