module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Limit

/-!
# Magnetic test values for cubic comparison

The comparison reads a single tensor at the center. We store just the
magnetic values and this one leading coefficient. Values on other label
patterns have no role in any of the tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {m : ℕ}

open scoped Classical

/-- The first-order magnetic coefficient, with zero on untested labels. -/
def magneticProbe (K : Kernel 2) (Δ B : ℝ) : ScalarStressKernel 2 (Fin 2)
  | 0, l, y => magneticExtension K 0 l y
  | m+1, l, y => match l 0 with
    | .inl _ => magneticExtension K (m+1) l y
    | .inr A =>
      if ∃ i T, Fin.tail l i = .inr T then 0
      else Shear.single K Δ B A (Sum.elim id (fun _ => 0) ∘ Fin.tail l) (y 0, Fin.tail y)

theorem magneticProbe_spin (K : Kernel 2) (Δ B : ℝ) (m : ℕ) (l : Fin m → Fin 2) :
    magneticProbe K Δ B m (.inl ∘ l) = K m l := by
  cases m <;> exact magneticExtension_spin K _ l

theorem magneticProbe_target (K : Kernel 2) (Δ B : ℝ) (c : Part) (l : Fin m → Fin 2)
    (y : Config 2 m) :
    target (magneticProbe K Δ B) c l y = Shear.single K Δ B (polarization c) l (0, y) := by
  simp [target, magneticProbe, withCenter, Function.comp_def]

theorem magneticProbe_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (c : Part)
    (l : Fin m → Fin 2) (J : ℕ) :
    TendstoUniformlyOn (fun t y => splitStress (magneticProbe K Δ B) Δ B (Real.sqrt 2 * t)
      (polarization c) 0 (.inl ∘ l) y)
      (target (magneticProbe K Δ B) c l) (𝓝[>] 0) (band m J) := by
  let L : Set (Point 2 × Config 2 m) := (fun y => (0, y)) '' band m J
  have hL : IsCompact L := (band_compact m J).image (continuous_const.prodMk continuous_id)
  have hsep : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact band_distinct hy
  have hu := Shear.uniform_single hν hS h (Shear.square_subpower hν hS h)
    (polarization c) B l hL hsep
  refine Metric.tendstoUniformlyOn_iff.mpr fun d hd => ?_
  filter_upwards [(UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2)).eventually
    (Metric.tendstoUniformlyOn_iff.mp hu d hd)] with t ht y hy
  rw [magneticProbe_target]
  exact ht (0, y) ⟨y, hy, rfl⟩

theorem magneticProbe_continuousAt (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (c : Part)
    (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective (withCenter y)) :
    ContinuousAt (target (magneticProbe K Δ B) c l) y := by
  obtain ⟨J, hJ⟩ := (eventually_band tendsto_id hy).exists
  have hm : band m J ∈ 𝓝 y := hJ
  refine ContinuousOn.continuousAt ?_ hm
  refine (magneticProbe_uniform hν hS h B c l J).continuousOn (Eventually.frequently ?_)
  filter_upwards [shifted_distinct m J] with t ht
  change ContinuousOn (fun p => splitStress (magneticExtension K) Δ B (Real.sqrt 2 * t)
    (polarization c) 0 (.inl ∘ l) p) _
  simp only [splitStress, zero_add, zero_sub]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun s _ =>
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_))
  have he : Continuous (fun p : Config 2 m => shifted t p j s) :=
    continuous_const.finCons (A := fun _ : Fin (m+2) => Point 2)
      (continuous_const.finCons (A := fun _ : Fin (m+1) => Point 2) continuous_id)
  have hc := (magneticExtension_conformal hν hS h).smooth (m+2)
    (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l)))
  exact hc.continuousOn.comp he.continuousOn fun p hp => ht j s p hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
