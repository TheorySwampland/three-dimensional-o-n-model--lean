module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Quadratic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! Domination of signed magnetic moments on the original lattice, with
the same field unit as in the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {b : Spacing} {f g : RealTest}

/-- The first real spin coordinate, evaluated against a scalar test. -/
def scalar (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing) (f : RealTest) :
    Observable := fun σ => (z b).val * S b σ (componentTest 0 f)

theorem scalar_continuous (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (hf : HasCompactSupport ⇑f) : Continuous (scalar S z b f) :=
  continuous_const.mul (continuous_raw_compact hS b (compact_first hf))

theorem scalar_sub (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing)
    (f g : RealTest) (σ : SpinConfiguration 2) :
    scalar S z b (f - g) σ = scalar S z b f σ - scalar S z b g σ := by
  have he : componentTest (N := 2) 0 (f - g) = componentTest 0 f - componentTest 0 g := by
    apply SchwartzMap.ext
    intro x
    simp only [componentTest_apply, sub_apply, sub_smul]
  simp only [scalar, he, map_sub, mul_sub]

theorem scalar_moment (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing) (m : ℕ) (f : RealTest) :
    (∫ σ, scalar S z b f σ ^ m ∂ν.toMeasure) =
      mixedMoment (law ν S z b) (fun _ : Fin m => componentTest 0 f) := by
  rw [law, (lattice_scaled hS z).mixedMoment_map]
  simp only [Fin.prod_const]
  rfl

theorem scalar_grid (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing) (m : ℕ)
    (hf : HasCompactSupport ⇑f) :
    (∫ σ, scalar S z b f σ ^ m ∂ν.toMeasure) =
      gridSum b (magneticWeight (fun _ : Fin m => f)) (spinKernel ν z b (fun _ => 0)) := by
  rw [scalar_moment ν hS z b m f]
  have h := magnetic_moment ν hS z b (fun _ : Fin m => 0) (f := fun _ => f) (fun _ => hf)
  simpa only [spinGrid, one_mul] using! h

/-- The bound compares every coefficient of the two grid sums before
summing. No uniform estimate at coinciding centers is needed. -/
theorem scalar_mono (hν : HasPositiveSpinMoments ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (b : Spacing) (m : ℕ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) {t : ℝ}
    (ht : ∀ x, |f x| ≤ t * g x) :
    (∫ σ, scalar S z b f σ ^ m ∂ν.toMeasure) ≤ t ^ m *
      ∫ σ, scalar S z b g σ ^ m ∂ν.toMeasure := by
  let X := spinKernel ν z b (fun _ : Fin m => 0)
  have hs (p : RealTest) (hp : HasCompactSupport ⇑p) :=
    summable_weight b (compact_magneticWeight (f := fun _ : Fin m => p) (fun _ => hp)) X
  rw [scalar_grid ν hS z b m hf, scalar_grid ν hS z b m hg, gridSum, gridSum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x => ?_) (hs f hf) ((hs g hg).mul_left _)
  rw [mul_left_comm (t ^ m), ← mul_assoc (t ^ m)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg b.property.le _)
  refine mul_le_mul_of_nonneg_right ?_ (spinKernel_nonneg hν z b _ _)
  simp only [magneticWeight, Function.comp_apply]
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg _)
    (fun i _ => ht (position b (x i)))
  simpa only [Finset.prod_mul_distrib, Fin.prod_const] using h

theorem scalar_bounded (hS : IsRawField S) (hl : HasFieldLimit atBot (law ν S z) μ)
    (m : ℕ) (f : RealTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (∫ σ, scalar S z (mesh n) f σ ^ m ∂ν.toMeasure) ≤ C := by
  have ht := ((hl.2 m (fun _ : Fin m => componentTest 0 f)).2.2).comp
    (NonGaussian.Ratio.tendsto_atBot_of_vanishing mesh_vanishing)
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨|C| + 1, by positivity, fun n => ?_⟩
  rw [scalar_moment ν hS z _ m f]
  exact ((hC (Set.mem_range_self n)).trans (le_abs_self _)).trans (le_add_of_nonneg_right
    zero_le_one)

/-- The smoothed magnetic coordinate on the original spin configurations. -/
def read (z : Spacing → Spacing) (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (h : ℝ) : Observable := Cell.signal z b (test f hf h)

theorem read_zero (z : Spacing → Spacing) (b : Spacing) (f : RealTest)
    (hf : HasCompactSupport ⇑f) : read z b f hf 0 = Cell.signal z b f := by
  unfold read
  rw [show test f hf 0 = f from SchwartzMap.ext (convolve_zero f)]

theorem read_raw (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) :
    read z b f hf h = scalar S z b (sampled b f hf h) :=
  funext (Cell.signal_raw hS z b (test f hf h) (test_compact hf h))

theorem read_continuous (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) :
    Continuous (read z b f hf h) :=
  (read_raw hS z b f hf h).symm ▸ scalar_continuous hS z b (sampled_compact b f hf h)

/-- Moment control holds uniformly over both the lattice index and the
smoothing parameter. The exponent is attained with the same compact
majorant at every scale. -/
theorem read_moment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (m : ℕ) (f : RealTest)
    (hf : HasCompactSupport ⇑f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h : ℝ, |h| ≤ 1 →
      (∫ σ, read z (mesh n) f hf h σ ^ m ∂ν.toMeasure) ≤ C ∧
      (∫ σ, (read z (mesh n) f hf h σ - read z (mesh n) f hf 0 σ) ^ m ∂ν.toMeasure) ≤
        (|h| ^ 7) ^ m * C := by
  obtain ⟨g, hg, hfg⟩ := sampled_majorant f hf
  obtain ⟨C, hC, hc⟩ := scalar_bounded hS hl m g
  have hp := (Threshold.reflected hν).2.2
  refine ⟨C, hC, ?_⟩
  filter_upwards [mesh_vanishing.eventually (gt_mem_nhds one_pos)] with n hn h hh
  have he := hfg (mesh n) hn.le h hh
  have hk := sampled_compact (mesh n) f hf
  simp only [read_raw hS, ← scalar_sub]
  constructor
  · have hb := scalar_mono hp hS z (mesh n) m (hk h) hg (t := 1) (fun x => by
      rw [one_mul]; exact (he x).1)
    simpa only [one_pow, one_mul] using hb.trans (mul_le_mul_of_nonneg_left (hc n)
      (by positivity))
  · exact (scalar_mono hp hS z (mesh n) m ((hk h).sub (hk 0)) hg
      (t := |h| ^ 7) (fun x => (he x).2)).trans
      (mul_le_mul_of_nonneg_left (hc n) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
