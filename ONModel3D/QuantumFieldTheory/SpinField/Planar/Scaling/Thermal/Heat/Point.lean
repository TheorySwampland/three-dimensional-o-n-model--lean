module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Passage
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.EvenMoment

/-! Fatou on dose times space. It suffices to know the separated point
limit of the actual heat mark in each of the three directions. No uniform
pointwise bound or convergence of a whole retained bond sum is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram XY
open Critical (Spacing)
open QFTInfra.Foundation
open scoped Topology

namespace DoseLimit

/-- Three parallel statements for the same heated row and the same
limiting scalar heat kernel. Each lattice term includes the factor
`1/T` from varying the inverse temperature. -/
def PointLimit (β t : ℝ) (T A : ℕ → ℝ) (p : ℕ → Charge Site)
    (a : ℕ → Spacing) (Ω : Set (Point 2)) (ρ : ℝ → Point 2 → ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → ∀ z ∈ Ω, ∀ i : Fin 3,
    Tendsto (fun n => A n * (Lattice.single (p n) (temperature β T n t) (T n)⁻¹
      (Collision.cell (a n) z, i) u * ((a n).val ^ 3)⁻¹)) atTop (𝓝 (ρ u z))

variable {β t : ℝ} {T A : ℕ → ℝ} {p : ℕ → Charge Site} {C : ℝ → ℝ}
  {a : ℕ → Spacing} {Ω : Set (Point 2)} {ρ : ℝ → Point 2 → ℝ}

theorem PointLimit.density (h : PointLimit β t T A p a Ω ρ) {u : ℝ} (hu : 0 ≤ u)
    {z : Point 2} (hz : z ∈ Ω) :
    Tendsto (fun n => A n * Lattice.density (p n) (temperature β T n t) (T n)⁻¹
      (a n) u z) atTop (𝓝 (3 * ρ u z)) := by
  simpa only [Lattice.density, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
    tendsto_finsetSum Finset.univ (fun i _ => h u hu z hz i)

private theorem integrate {s : ℝ} (hs : 0 ≤ s) (hΩ : MeasurableSet Ω)
    (hi : Integrable ((Ioc 0 s ×ˢ Ω).indicator (fun v : ℝ × Point 2 => 3 * ρ v.1 v.2))) :
    (∫ v : ℝ × Point 2, (Ioc 0 s ×ˢ Ω).indicator (fun v => 3 * ρ v.1 v.2) v) =
      3 * (∫ u in (0 : ℝ)..s, ∫ z in Ω, ρ u z) := by
  let g := (Ioc 0 s ×ˢ Ω).indicator (fun v : ℝ × Point 2 => 3 * ρ v.1 v.2)
  have he (u : ℝ) : (∫ z, g (u,z)) =
      (Ioc 0 s).indicator (fun u => 3 * ∫ z in Ω, ρ u z) u := by
    by_cases hu : u ∈ Ioc 0 s
    · rw [indicator_of_mem hu, ← integral_const_mul, ← integral_indicator hΩ]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Ω
      · exact (indicator_of_mem (show (u,z) ∈ Ioc 0 s ×ˢ Ω from ⟨hu, hz⟩) _).trans
          (indicator_of_mem hz (fun a => 3 * ρ u a)).symm
      · have hn : (u,z) ∉ Ioc 0 s ×ˢ Ω := fun hh => hz hh.2
        exact (indicator_of_notMem hn _).trans (indicator_of_notMem hz (fun a => 3 * ρ u a)).symm
    · simp [g, indicator, Set.mem_prod, hu]
  change Integrable g at hi
  change (∫ v, g v) = _
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod g hi]
  simp only [he, integral_indicator measurableSet_Ioc, integral_const_mul,
    intervalIntegral.integral_of_le hs]

/-- All lattice bonds vary before restriction to the measured region.
The limit uses the same external factor throughout the dose interval. -/
theorem loss_of_point (h : DoseLimit β t T A p C) (hΩ : MeasurableSet Ω)
    (hp : PointLimit β t T A p a Ω ρ) {s : ℝ} (hs : 0 ≤ s) :
    3 * (∫ u in (0 : ℝ)..s, ∫ z in Ω, ρ u z) ≤ C 0 - C s := by
  let D := Ioc 0 s ×ˢ Ω
  have hm : MeasurableSet D := measurableSet_Ioc.prod hΩ
  let F (n : ℕ) := fun v => A n * Lattice.grid (p n) (temperature β T n t)
    (T n)⁻¹ (a n) s (Lattice.cutoff a n) v
  let g := D.indicator (fun v : ℝ × Point 2 => 3 * ρ v.1 v.2)
  have he : ∀ᶠ n in atTop, 0 ≤ A n ∧ 0 ≤ (T n)⁻¹ ∧ s * (T n)⁻¹ ≤ temperature β T n t := by
    filter_upwards [h.factor, h.units.eventually_gt_atTop 0,
      (h.units.const_div_atTop (t+s)).eventually_lt_const h.positive] with n ha hn hu
    refine ⟨ha, inv_nonneg.mpr hn.le, ?_⟩
    rw [temperature, ← div_eq_mul_inv, le_sub_iff_add_le', ← add_div]
    exact hu.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hn (i : ℕ) := hN (i+N) (Nat.le_add_left _ _)
  have hi (i : ℕ) : Integrable (F (i+N)) :=
    (Lattice.grid_integrable _ _ _ (hn i).2.1 (hn i).2.2).const_mul _
  have hpos (i : ℕ) (v : ℝ × Point 2) : 0 ≤ F (i+N) v :=
    mul_nonneg (hn i).1 (Lattice.grid_nonneg _ _ _ (hn i).2.1 (hn i).2.2 v)
  have ht (v : ℝ × Point 2) :
      Tendsto (fun i => D.indicator (F (i+N)) v) atTop (𝓝 (g v)) := by
    by_cases hv : v ∈ D
    · simp only [g, indicator_of_mem hv]
      refine ((hp.density hv.1.1.le hv.2).comp (tendsto_add_atTop_nat N)).congr' ?_
      filter_upwards [(tendsto_add_atTop_nat N).eventually (Lattice.eventually_cutoff a v.2)]
        with i hcut
      exact congrArg (A (i+N) * ·) (Lattice.grid_eq _ _ _ hv.1 hcut).symm
    · simp only [g, indicator_of_notMem hv]
      exact tendsto_const_nhds
  have hgi : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => ((hi i).indicator hm).aestronglyMeasurable) (ae_of_all _ ht)
  apply le_of_forall_gt_imp_ge_of_dense
  intro K hK
  have hx := ((h.limit 0 le_rfl).sub (h.limit s hs)).eventually_lt_const hK
  have hupper : ∀ᶠ i in atTop, (∫ v, D.indicator (F (i+N)) v) ≤ K := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually hx] with i hki
    refine (integral_mono ((hi i).indicator hm) (hi i)
      (indicator_le_self' fun v _ => hpos i v)).trans ?_
    unfold F
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (Lattice.grid_bound _ _ _ hs
      (hn i).2.1 (hn i).2.2) (hn i).1).trans ?_
    rw [mul_sub, show temperature β T (i+N) t - s * (T (i+N))⁻¹ =
      temperature β T (i+N) (t+s) by
        rw [temperature, temperature, add_div, sub_add_eq_sub_sub, div_eq_mul_inv s]]
    simpa only [add_zero] using hki.le
  have hf := Critical.Rotation.fatou_bound (fun i => (hi i).indicator hm)
    (fun i => indicator_nonneg (fun v _ => hpos i v)) hgi ht hupper
  exact (integrate (ρ := ρ) hs hΩ hf.1).symm.trans_le hf.2

end DoseLimit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
