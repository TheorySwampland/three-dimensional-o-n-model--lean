module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Region
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.EvenMoment

/-! Fatou passage from the actual heated free rows to a finite region
in the continuum. The normalization of the external magnetic word cannot
change during the dose integral. Pointwise convergence at each dose is
sufficient even without a dominating function uniform in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open scoped Topology

/-- The realization is indexed by `n`. All lattice quantities, including
the thermal unit, may already have been restricted to a subsequence. -/
structure DoseLimit (β t : ℝ) (T A : ℕ → ℝ) (p : ℕ → Charge Site) (C : ℝ → ℝ) : Prop where
  positive : 0 < β
  units : Tendsto T atTop atTop
  factor : ∀ᶠ n in atTop, 0 ≤ A n
  limit : ∀ u : ℝ, 0 ≤ u → Tendsto (fun n => A n *
    readCharge (freeState (temperature β T n (t+u))) (p n)) atTop (𝓝 (C u))

namespace DoseLimit

variable {β t : ℝ} {T A : ℕ → ℝ} {p : ℕ → Charge Site} {C : ℝ → ℝ}

private theorem admissible (h : DoseLimit β t T A p C) (s : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ A n ∧ 0 ≤ (T n)⁻¹ ∧ s * (T n)⁻¹ ≤ temperature β T n t := by
  filter_upwards [h.factor, h.units.eventually_gt_atTop 0,
    (h.units.const_div_atTop (t+s)).eventually_lt_const h.positive] with n ha hn hu
  refine ⟨ha, inv_nonneg.mpr hn.le, ?_⟩
  rw [temperature, ← div_eq_mul_inv, le_sub_iff_add_le', ← add_div]
  exact hu.le

private theorem shift (β t s : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    temperature β T n (t+s) = temperature β T n t - s*(T n)⁻¹ := by
  rw [temperature, temperature, add_div, sub_add_eq_sub_sub, div_eq_mul_inv s]

theorem monotone (h : DoseLimit β t T A p C) {s : ℝ} (hs : 0 ≤ s) :
    C s ∈ Icc (0 : ℝ) (C 0) := by
  constructor
  · refine ge_of_tendsto (h.limit s hs) ?_
    filter_upwards [h.admissible s] with n hn
    rw [shift]
    exact mul_nonneg hn.1 ((NonGaussian.Dipole.local_charge _).nonneg
      (sub_nonneg.mpr hn.2.2))
  · refine le_of_tendsto_of_tendsto (h.limit s hs) (h.limit 0 le_rfl) ?_
    filter_upwards [h.admissible s] with n hn
    rw [shift, add_zero]
    exact mul_le_mul_of_nonneg_left (Lattice.monotone _ hs hn.2.1 hn.2.2) hn.1

/-- The fixed-dose dilation identity suffices for the magnetic probe.
Monotonicity here follows directly from the free lattice. -/
theorem uniform {f : ℝ → ℝ} {y a : ℝ} (h : DoseLimit β t T A p C)
    (ht : 0 < t) (hy : 0 < y) (ha : 0 ≤ a) (hunit : C 0 = 1)
    (hchange : ∀ x ∈ Icc (0 : ℝ) 1, (1+x)^a * f x = C (increment t y x)) :
    UniformDose C f t y a :=
  ⟨ht, hy, ha, hunit, fun _ hu => hunit ▸ h.monotone hu, hchange⟩

/-- Fixed-region convergence of the actual bond sum. A common thermal
unit for all three directions produces the factor `3`. -/
def MarkLimit (β t : ℝ) (T A : ℕ → ℝ) (p : ℕ → Charge Site)
    (B : ℕ → Finset LatticeBond) (b : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → Tendsto (fun n => A n *
    Lattice.response (B n) (p n) (temperature β T n t) (T n)⁻¹ u) atTop (𝓝 (3 * b u))

variable {B : ℕ → Finset LatticeBond} {b : ℝ → ℝ}

/-- Apply Fatou on one finite dose interval at a time, after the
thermodynamic limit and before any exhaustion of the continuum. -/
theorem loss (h : DoseLimit β t T A p C) (hb : MarkLimit β t T A p B b)
    (hc : Continuous b) {s : ℝ} (hs : 0 ≤ s) :
    3 * (∫ u in (0 : ℝ)..s, b u) ≤ C 0 - C s := by
  let f (n : ℕ) (u : ℝ) := A n *
    Lattice.response (B n) (p n) (temperature β T n t) (T n)⁻¹ u
  let g (u : ℝ) := 3 * b u
  let J := Ioc (0 : ℝ) s
  have hm : MeasurableSet J := measurableSet_Ioc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.admissible s)
  have hn (i : ℕ) := hN (i+N) (Nat.le_add_left _ _)
  have hi (i : ℕ) : Integrable (J.indicator (f (i+N))) := by
    apply IntegrableOn.integrable_indicator _ hm
    exact Integrable.const_mul (Lattice.integrable _ _ (hn i).2.1 (hn i).2.2) _
  have hp (i : ℕ) (u : ℝ) : 0 ≤ J.indicator (f (i+N)) u := by
    by_cases hu : u ∈ J
    · rw [indicator_of_mem hu]
      exact mul_nonneg (hn i).1 (Lattice.nonneg _ _ (hn i).2.1 (sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_right hu.2 (hn i).2.1).trans (hn i).2.2)))
    · rw [indicator_of_notMem hu]
  have hl (u : ℝ) : Tendsto (fun i => J.indicator (f (i+N)) u) atTop (𝓝 (J.indicator g u)) := by
    by_cases hu : u ∈ J
    · simp only [indicator_of_mem hu]
      exact (hb u hu.1.le).comp (tendsto_add_atTop_nat N)
    · simp only [indicator_of_notMem hu]
      exact tendsto_const_nhds
  have hg : AEStronglyMeasurable (J.indicator g) volume :=
    ((continuous_const.mul hc).aestronglyMeasurable).indicator hm
  apply le_of_forall_gt_imp_ge_of_dense
  intro K hK
  have hx := ((h.limit 0 le_rfl).sub (h.limit s hs)).eventually_lt_const hK
  have hupper : ∀ᶠ i in atTop, (∫ u, J.indicator (f (i+N)) u) ≤ K := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually hx] with i hki
    rw [integral_indicator hm, ← intervalIntegral.integral_of_le hs]
    unfold f
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (Lattice.retained _ _ hs (hn i).2.1 (hn i).2.2)
      (hn i).1).trans ?_
    rw [mul_sub, ← shift]
    simpa only [add_zero] using hki.le
  have hfatou := (Critical.Rotation.fatou_bound hi hp hg hl hupper).2
  rw [integral_indicator hm, ← intervalIntegral.integral_of_le hs] at hfatou
  simpa only [g, intervalIntegral.integral_const_mul] using hfatou

end DoseLimit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
