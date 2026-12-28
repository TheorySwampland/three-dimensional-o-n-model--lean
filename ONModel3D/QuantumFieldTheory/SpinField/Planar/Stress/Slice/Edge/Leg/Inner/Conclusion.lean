module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Assembly

/-! # A uniform limit for each frozen center integral -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

private theorem abs_cutoff {F : Space n → ℝ} {L : Set (Space n)}
    (hF : IntegrableOn F L) (t : Spacing) (m : ℕ) :
    |∫ q in L, cutoff m t q * F q| ≤ ∫ q in L, |F q| := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) hF.abs (ae_of_all _ fun q => ?_))
  change ‖cutoff m t q * F q‖ ≤ |F q|
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le m t q)

theorem radial_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) (k : Fin n) :
    ∃ E : Spacing → ℝ, Tendsto E atBot (𝓝 0) ∧
      ∀ᶠ t in (atBot : Filter Spacing), ∀ j : ℕ, 2 * shellSize j ≤ d * t.val →
        |radialIntegral K Δ B t f A j k| ≤ E t := by
  obtain ⟨R,U,hb⟩ := supports hf hA
  let L := window n (R+d) d
  let F := total K Δ f A k
  have hs := total_square hν hS h hA hb hd k
  have hz := hs.small (window_compact _ _ _).measure_lt_top.ne
    (ae_restrict_of_ae (ae_total_zero hν hS h hA k))
  have he : Tendsto (fun t => ∫ q in L, |F t q|) atBot (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hz ε hε] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun q => abs_nonneg _)]
    exact ht
  have hh := he.const_mul |price Δ B|
  rw [mul_zero] at hh
  refine ⟨_, hh, ?_⟩
  obtain ⟨_,_,hs'⟩ := hs
  filter_upwards [hs', eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with t ht ht' m hm
  rw [radial_eq hν hS h B hA hb hd ht' hm k, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cutoff ht.1 t m) (abs_nonneg _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
