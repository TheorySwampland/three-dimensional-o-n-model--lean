module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import Mathlib.Analysis.Analytic.Uniqueness
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import NonzeroQFT.AngularVolume
import NonzeroQFT.AngularDensityUniqueness
import UniqueCFT.Field.AnalyticGeometry

/-!
# Detection on a product of open sets

The open sets may coincide. Their product contains a distinct configuration,
where small independent unit bumps recover the kernel. Analytic uniqueness
then propagates a zero through the whole separated configuration space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open Critical Critical.Rotation QFTInfra.Foundation MeasureTheory Filter Metric Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (ae_injective_config isOpen_setOf_injective_config unitBumpTest isUnitBumpAt_unitBumpTest
   IsUnitBumpAt configBump_mass)
open scoped Topology

variable {n : ℕ} {K : Config 2 n → ℂ} {U : Fin n → Set (Point 2)}

private theorem exists_radius (hu : ∀ i, IsOpen (U i)) {x : Config 2 n}
    (hx : Function.Injective x) (hxU : ∀ i, x i ∈ U i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ (∀ i, closedBall (x i) r ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (closedBall (x i) r) (closedBall (x j) r)) := by
  have hU : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, closedBall (x i) r ⊆ U i := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp ((hu i).mem_nhds (hxU i))
    exact (eventually_le_nhds hs).mono fun _ hr => (closedBall_subset_closedBall hr).trans hsub
  have hd : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, i ≠ j → r + r < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have ht : Tendsto (fun r : ℝ => r+r) (𝓝 0) (𝓝 0) := by
        simpa only [id_eq, zero_add] using (tendsto_id (x := 𝓝 (0 : ℝ))).add tendsto_id
      exact (ht.eventually_lt_const (dist_pos.mpr (hx.ne hij))).mono fun _ h _ => h
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hle, hs, hp⟩ := (hpos.and
    (((eventually_le_nhds hδ).and (hU.and hd)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r, hr, hle, hs, fun i j hij => closedBall_disjoint_closedBall (hp i j hij)⟩

/-- Only nonnegative real test factors are needed, even for a complex density. -/
private theorem local_zero
    (ha : AnalyticOnNhd ℝ K {x | Function.Injective x}) (hu : ∀ i, IsOpen (U i))
    (hz : ∀ g : Fin n → RealTest, (∀ i y, 0 ≤ g i y) → (∀ i, HasCompactSupport ⇑(g i)) →
      (∀ i, tsupport ⇑(g i) ⊆ U i) →
      (Pairwise fun i j => Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j))) →
      (∫ y, K y * ∏ i, (g i (y i) : ℂ)) = 0)
    (x : Config 2 n) (hx : Function.Injective x) (hxU : ∀ i, x i ∈ U i) : K x = 0 := by
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  have hnear := Metric.tendsto_nhds.mp (ha x hx).continuousAt _ (half_pos hpos)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((isOpen_setOf_injective_config 2 n).mem_nhds hx) hnear)
  obtain ⟨r, hr, hle, hU, hdis⟩ := exists_radius hu hx hxU hδ
  let g := fun i => unitBumpTest (x i) r hr
  have hb (i) : IsUnitBumpAt (g i) (x i) r := isUnitBumpAt_unitBumpTest _ _ _
  have hs (i) : tsupport ⇑(g i) ⊆ closedBall (x i) r :=
    closure_minimal (hb i).support isClosed_closedBall
  let T := productTest g
  have ht : tsupport ⇑T ⊆ closedBall x δ :=
    (productTest_support hr.le hb).trans (closedBall_subset_closedBall hle)
  have he : (∫ y, K y * T y) = 0 := by
    simpa only [T, productTest_apply, Complex.ofReal_prod] using
      hz g (fun i => (hb i).nonneg) (fun i => (hb i).hasCompactSupport)
        (fun i => (hs i).trans (hU i)) (fun i j hij => (hdis hij).mono (hs i) (hs j))
  have hc : HasCompactSupport ⇑T :=
    (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _) ht
  have hT := T.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hi : Integrable (fun y => K y * T y) := by
    have hK : ContinuousOn K (tsupport ⇑T) :=
      fun y hy => (ha y (hball (ht hy)).1).continuousAt.continuousWithinAt
    have h := (hK.mul T.continuous.continuousOn).integrableOn_compact (μ := volume) hc
    exact h.integrable_of_forall_notMem_eq_zero fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hmass : (∫ y, T y) = 1 := productTest_mass hb
  have hnorm : (∫ y, ‖T y‖) = 1 := by
    simp only [T, productTest_norm hb]
    exact configBump_mass x r hr
  have hbound : ‖∫ y, K y * T y - K x * T y‖ ≤ ∫ y, ‖K x‖ / 2 * ‖T y‖ := by
    refine norm_integral_le_of_norm_le (hT.norm.const_mul _) (Eventually.of_forall fun y => ?_)
    rw [← sub_mul, norm_mul]
    by_cases hy : T y = 0
    · simp [hy]
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hball (ht (subset_tsupport _ hy))).2.le (norm_nonneg _)
  rw [integral_sub hi (hT.const_mul _), he, integral_const_mul, hmass, mul_one, zero_sub,
    norm_neg, integral_const_mul, hnorm, mul_one] at hbound
  exact (half_lt_self hpos).not_ge hbound

/-- Equality on compact nonnegative products in one nonempty open box
determines the analytic kernel on every configuration of distinct points. -/
theorem zero_of_open_products
    (ha : AnalyticOnNhd ℝ K {x | Function.Injective x}) (hu : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (hz : ∀ g : Fin n → RealTest, (∀ i y, 0 ≤ g i y) → (∀ i, HasCompactSupport ⇑(g i)) →
      (∀ i, tsupport ⇑(g i) ⊆ U i) →
      (Pairwise fun i j => Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j))) →
      (∫ y, K y * ∏ i, (g i (y i) : ℂ)) = 0) :
    ∀ x, Function.Injective x → K x = 0 := by
  choose x hx using hne
  have ho : IsOpen (univ.pi U) := isOpen_set_pi finite_univ fun i _ => hu i
  obtain ⟨y, hy, hi⟩ := (Measure.dense_of_ae (ae_injective_config n)).inter_open_nonempty _
    ho ⟨x, fun i _ => hx i⟩
  have he : K =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hy, (isOpen_setOf_injective_config 2 n).mem_nhds hi] with z hzU hzi
    exact local_zero ha hu hz z hzi (fun i => hzU i trivial)
  exact fun _ h => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (UniqueCFT.isPreconnected_distinct_config n) hi he h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
