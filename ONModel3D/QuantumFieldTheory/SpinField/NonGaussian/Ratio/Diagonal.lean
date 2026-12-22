module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann

/-! Positivity at all sufficiently small spacings. A single sample in the
positive set of a test gives a positive diagonal term of its variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {e : SpinSpace N} {f : RealTest}

/-- The rounded lattice point is in a positive open set of the window
whenever the spacing is less than the radius of a ball in that set. -/
theorem eventually_positive_sample (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hf : f ≠ 0) (hn : ∀ x, 0 ≤ f x) :
    ∀ᶠ b in (atBot : Filter Spacing), ∃ x, 0 < sampleCoeff ν b f x := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (SchwartzMap.ext h)
  have hp : ∀ᶠ y in 𝓝 x, 0 < f y :=
    f.continuous.continuousAt.eventually (lt_mem_nhds ((hn x).lt_of_ne hx.symm))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [eventually_lt_atBot (⟨r, hr⟩ : Spacing)] with b hb
  refine ⟨translationSite b.val x, mul_pos (amplitude_pos hg (meshRadius_pos b)) (hball ?_)⟩
  rw [dist_eq_norm]
  exact (norm_latticePoint_translationSite_sub_le b.property x).trans_lt hb

/-- Keep just the pair at a marked site. No strict lower bound on the
off-diagonal correlation is required. -/
theorem diagonal_le_spinForm (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    {S : Finset Site} {x : Site} (hx : x ∈ S) {c : Site → ℝ} (hc : ∀ y, 0 ≤ c y) :
    c x ^ 2 ≤ spinForm ν S c := by
  have hn (u v : Site) : 0 ≤ c u * c v * spinTwoPoint ν (v - u) :=
    mul_nonneg (mul_nonneg (hc u) (hc v)) (hg _)
  calc
    c x ^ 2 = c x * c x * spinTwoPoint ν (x - x) := by rw [sq, sub_self, spinTwoPoint_zero, mul_one]
    _ ≤ ∑ v ∈ S, c x * c v * spinTwoPoint ν (v - x) :=
      Finset.single_le_sum (fun v _ => hn x v) hx
    _ ≤ spinForm ν S c :=
      Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hn u v) hx

theorem eventually_variance_pos (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    {hg : ∀ x, 0 ≤ spinTwoPoint ν x} (hF : IsLatticeField (varianceUnit ν hg) F)
    (he : ‖e‖ = 1) {g : SpinTest N} (h : ∀ x, g x = f x • e)
    (hf : f ≠ 0) (hn : ∀ x, 0 ≤ f x) :
    ∀ᶠ b in (atBot : Filter Spacing), 0 < ∫ ω, (ω g)^2 ∂(ν.map (F b)).toMeasure := by
  filter_upwards [eventually_positive_sample hg hf hn] with b hb
  obtain ⟨x, hx⟩ := hb
  let i : Fin N := ⟨0, N.pos⟩
  have hh := mixedMoment_eq_component hs hF b i he
    (f := fun _ : Fin 2 => f) (g := fun _ => g) (fun _ => h)
  conv_rhs at hh => rw [hF.mixedMoment_map]
  simp only [mixedMoment, Fin.prod_const] at hh
  rw [hh]
  refine (div_pos (pow_pos hx 2) (show 0 < (N : ℝ) by positivity)).trans_le ?_
  apply ge_of_tendsto (tendsto_integral_cutoff hF b i f (continuous_id.pow 2))
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with S hS
  change sampleCoeff ν b f x ^ 2 / (N : ℝ) ≤
    ∫ σ, (weightedSpin S (sampleCoeff ν b f) σ i)^2 ∂ν.toMeasure
  rw [hs.integral_weightedSpin_sq ht]
  refine div_le_div_of_nonneg_right (diagonal_le_spinForm hg (hS (by simp)) ?_) (by positivity)
  exact fun y => mul_nonneg (amplitude_pos hg (meshRadius_pos b)).le (hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio
end
