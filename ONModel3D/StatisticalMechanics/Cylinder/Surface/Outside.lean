module

public import ONModel3D.StatisticalMechanics.Cylinder.Surface.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Omit the field inside a patch and bound the change in the exponent by its total field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw)
open Real (exp)
open scoped Classical

variable {N : ℕ+} {β h κ : ℝ} {π : ProbabilityMeasure (SpinConfiguration N)}
  {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {R : ℕ} {Λ : Finset Site}

def source (p : Site →+ T) (Λ : Finset Site) (h : ℝ) (σ : PeriodicConfig N T) :=
  h * ∑ i ∈ Finset.univ \ Λ.image p, (σ i).val 0

theorem continuous_source (N : ℕ+) (p : Site →+ T) (Λ : Finset Site) (h : ℝ) :
    Continuous (source (N := N) p Λ h) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (EuclideanSpace.proj 0).continuous.comp (continuous_subtypeVal.comp (continuous_apply i)))

theorem source_overwrite (hi : Set.InjOn p (Λ : Set Site)) (h : ℝ)
    (σ : PeriodicConfig N T) (η : Pattern N Λ) :
    source p Λ h (overwrite (patchEmbedding p Λ hi) σ η) = source p Λ h σ := by
  unfold source
  refine congrArg (h * ·) (Finset.sum_congr rfl fun i hi' => ?_)
  rw [overwrite_outside]
  rintro ⟨u,hu⟩
  exact (Finset.mem_sdiff.mp hi').2 (Finset.mem_image.mpr ⟨u.val,u.property,hu⟩)

theorem source_error (hh : 0 ≤ h) (p : Site →+ T) (Λ : Finset Site)
    (σ : PeriodicConfig N T) :
    |h * total 0 σ - source p Λ h σ| ≤ h * Λ.card := by
  rw [source, total, ← mul_sub, ← Finset.sum_sdiff (Finset.subset_univ (Λ.image p)),
    add_sub_cancel_left, abs_mul, abs_of_nonneg hh]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hh
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => Activation.abs_coord_le 0 (σ i)).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr Finset.card_image_le

def outside (N : ℕ+) (β : ℝ) (p : Site →+ T) (Λ : Finset Site) (h : ℝ) :
    ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(torusLaw N β p).toMeasure.tilted (source p Λ h),
    isProbabilityMeasure_tilted
      ((continuous_source N p Λ h).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))⟩

theorem integral_outside (β h : ℝ) (p : Site →+ T) (Λ : Finset Site)
    (F : PeriodicConfig N T → ℝ) :
    (∫ σ, F σ ∂(outside N β p Λ h).toMeasure) =
      (∫ σ, F σ * exp (source p Λ h σ) ∂(torusLaw N β p).toMeasure) /
        ∫ σ, exp (source p Λ h σ) ∂(torusLaw N β p).toMeasure := by
  rw [outside, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface
end
