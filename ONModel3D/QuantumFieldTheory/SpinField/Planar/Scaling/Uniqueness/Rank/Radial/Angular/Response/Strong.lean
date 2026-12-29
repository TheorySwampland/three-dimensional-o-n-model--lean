module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Probed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Bound

/-! Pairing a measured response with a moving density only requires
convergence in square mean of the density, also after a bounded weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical MeasureTheory Filter QFTInfra.Foundation
open scoped Topology
namespace Response

variable {n : ℕ} {U : Set (Point 2)} {K S : Set (Config 2 n)}
    {ι : Type*} {l : Filter ι} {μ : Measure (Config 2 n)}
    {F : ι → Config 2 n → ℝ} {f w : Config 2 n → ℝ}

variable {D : Set (Point 2)} {G : ι → Config 2 n → ℝ} {g : Config 2 n → ℝ}

structure Strong (l : Filter ι) (D U : Set (Point 2)) (G : ι → Config 2 n → ℝ)
    (g : Config 2 n → ℝ) : Prop where
  continuous : ContinuousOn g (safe U n)
  mem : MemLp g 2 (domain D n)
  eventual : ∀ᶠ i in l, MemLp (G i) 2 (domain D n)
  limit : Tendsto (fun i => cost (domain D n) (fun z => G i z - g z)) l (𝓝 0)

section Weight

variable {M : ℝ}

theorem weighted (hg : MemLp g 2 μ) (hw : Measurable w) (hb : ∀ᵐ z ∂μ, |w z| ≤ M) :
    MemLp (fun z => w z * g z) 2 μ := by
  apply (hg.norm.const_mul M).mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [hb] with z hz
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (w z)]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem weighted_cost (hg : MemLp g 2 μ) (hw : Measurable w) (hb : ∀ᵐ z ∂μ, |w z| ≤ M) :
    cost μ (fun z => w z * g z) ≤ M^2 * cost μ g := by
  rw [cost,cost,← integral_const_mul]
  refine integral_mono_ae (weighted hg hw hb).integrable_sq (hg.integrable_sq.const_mul _) ?_
  filter_upwards [hb] with z hz
  change (w z * g z)^2 ≤ _
  rw [mul_pow,← sq_abs (w z)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 2) (sq_nonneg _)

end Weight

theorem Strong.weight (hg : Strong l D U G g)
    (hc : ContinuousOn w (safe U n)) (hw : Measurable w)
    {M : ℝ} (hb : ∀ᵐ z ∂domain D n, |w z| ≤ M) :
    Strong l D U (fun i z => w z * G i z) (fun z => w z * g z) := by
  refine ⟨hc.mul hg.continuous,weighted hg.mem hw hb,
    hg.eventual.mono fun _ h => weighted h hw hb,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) (by
      simpa only [mul_zero] using hg.limit.const_mul (M^2))
    (Eventually.of_forall fun _ => cost_nonneg _ _) ?_
  filter_upwards [hg.eventual] with i hi
  simp only [← mul_sub]
  exact weighted_cost (hi.sub hg.mem) hw hb

theorem Probed.pair [l.NeBot] (h : Probed l D U F f) (hg : Strong l D U G g)
    (hs : ∀ᵐ z ∂domain D n, z ∈ safe U n ∨ g z = 0) :
    Integrable (fun z => f z*g z) (domain D n) ∧
    Tendsto (fun i => ∫ z, F i z * G i z ∂domain D n) l (𝓝 (∫ z, f z*g z ∂domain D n)) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr h.compact.measure_lt_top.ne
  have h₁ := bound (safe_open h.opened n) h.bounded.choose_spec h.continuous h.continuous_tested
  have hi : Integrable (fun z => f z * g z) (domain D n) := by
    apply (h₁.integrable_mul hg.mem).congr
    filter_upwards [hs] with z hz
    change (safe U n).indicator f z * g z = f z * g z
    rcases hz with hz|hz
    · simp only [Set.indicator_of_mem hz]
    simp only [hz,mul_zero]
  exact ⟨hi,h.variable_test hg.mem hg.continuous hs hi hg.eventual hg.limit⟩

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
