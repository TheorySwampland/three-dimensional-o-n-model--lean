module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Lipschitz
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Replace a rounded product test by its continuous version on a
compact observation domain. A uniform integral square bound on the
measured response suffices, with no uniform pointwise hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical MeasureTheory QFTInfra.Foundation

namespace Quadrature

variable {ι : Type*} {l : Filter ι} {z : ι → Point 2 → Point 2} {D : Set (Point 2)}
    {n : ℕ} {M : ℝ}

abbrev law (D : Set (Point 2)) (n : ℕ) : Measure (Config 2 n) :=
  Measure.pi (fun _ : Fin n => volume.restrict D)

theorem inside (hD : IsCompact D) (n : ℕ) :
    ∀ᵐ x ∂law D n, ∀ j, x j ∈ D := by
  rw [law,← Measure.restrict_pi_pi]
  refine (ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin n => hD.measurableSet)).mono ?_
  exact fun x hx j => hx j (Set.mem_univ _)

def weight (g : Fin n → RealTest) (z : Point 2 → Point 2) (x : Config 2 n) :=
  ∏ j, g j (z (x j))

theorem measurable (g : Fin n → RealTest) {y : Point 2 → Point 2} (hy : Measurable y) :
    Measurable (weight g y) :=
  Finset.measurable_prod _ fun j _ => (g j).continuous.measurable.comp
    (hy.comp (measurable_pi_apply _))

def bound (g : Fin n → RealTest) : ℝ := ∏ j, SchwartzMap.seminorm ℝ 0 0 (g j)

theorem le_bound (g : Fin n → RealTest) (z : Point 2 → Point 2) (x : Config 2 n) :
    |weight g z x| ≤ bound g := by
  rw [weight,Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  exact (Real.norm_eq_abs _).symm.le.trans ((g i).norm_le_seminorm ℝ _)

theorem mem (hD : IsCompact D) (g : Fin n → RealTest)
    {y : Point 2 → Point 2} (hy : Measurable y) :
    MemLp (weight g y) 2 (law D n) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  refine MemLp.of_bound (measurable g hy).aestronglyMeasurable (bound g) ?_
  exact Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (le_bound g y x)

variable [l.IsCountablyGenerated]

theorem vanishes (hD : IsCompact D)
    (hz : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ D, dist (z i x) x < ε)
    (hm : ∀ i, Measurable (z i)) (g : Fin n → RealTest) :
    Tendsto (fun i => ∫ x, (weight g (z i) x - weight g id x)^2 ∂law D n) l (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  rw [← show (∫ _ : Config 2 n, (0:ℝ) ∂law D n) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (bound g + bound g)^2)
    (Eventually.of_forall fun i => ?_) ?_ (integrable_const _) ?_
  · exact ((measurable g (hm i)).sub (measurable g measurable_id)).pow_const 2
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (le_bound g _ x) (le_bound g _ x))) _
  · filter_upwards [inside hD n] with x hx
    have ht : Tendsto (fun i => weight g (z i) x) l (𝓝 (weight g id x)) := by
      refine tendsto_finsetProd _ fun k _ => ((g k).continuous.tendsto (x k)).comp ?_
      exact Metric.tendsto_nhds.mpr fun ε he => (hz ε he).mono fun i hi => hi _ (hx k)
    simpa using (ht.sub_const (weight g id x)).pow 2

theorem close (hD : IsCompact D)
    (hz : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ D, dist (z i x) x < ε)
    (hm : ∀ i, Measurable (z i)) (g : Fin n → RealTest) (f : ι → Config 2 n → ℝ)
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (law D n) ∧ ∫ x, (f i x)^2 ∂law D n ≤ M) :
    Tendsto (fun i => (∫ x, f i x * ∏ j, g j (z i (x j)) ∂law D n) -
      ∫ x, f i x * ∏ j, g j (x j) ∂law D n) l (𝓝 0) := by
  have ht := ((vanishes hD hz hm g).sqrt).const_mul (Real.sqrt M)
  rw [Real.sqrt_zero,mul_zero] at ht
  refine squeeze_zero_norm' (hf.mono fun i hi => ?_) ht
  have hs := mem hD g (hm i)
  have ht' := mem hD g measurable_id
  rw [Real.norm_eq_abs]
  change |(∫ x, f i x * weight g (z i) x ∂law D n) -
    ∫ x, f i x * weight g id x ∂law D n| ≤ _
  rw [← integral_sub (f := fun x => f i x * weight g (z i) x)
    (g := fun x => f i x * weight g id x) (hi.1.integrable_mul hs) (hi.1.integrable_mul ht')]
  simp_rw [← mul_sub]
  exact (OrderedPhase.Wick.abs_integral_mul_le_sqrt hi.1.integrable_sq
    (hs.sub ht').integrable_sq).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi.2) (Real.sqrt_nonneg _))

theorem transfer (hD : IsCompact D)
    (hz : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ D, dist (z i x) x < ε)
    (hm : ∀ i, Measurable (z i)) (g : Fin n → RealTest) (f : ι → Config 2 n → ℝ)
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (law D n) ∧ ∫ x, (f i x)^2 ∂law D n ≤ M)
    {b : ℝ} (ht : Tendsto (fun i => ∫ x, f i x * ∏ j, g j (z i (x j)) ∂law D n) l (𝓝 b)) :
    Tendsto (fun i => ∫ x, f i x * ∏ j, g j (x j) ∂law D n) l (𝓝 b) := by
  simpa only [sub_sub_cancel,sub_zero] using ht.sub (close hD hz hm g f hf)

end Quadrature

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
