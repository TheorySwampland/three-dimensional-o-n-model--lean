module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Integral

/-!
# Double contact for the continuum magnetic pair

The same row bound passes to the limiting kernel without assuming
regularity on its diagonals. The cutoff is only required to be
almost everywhere measurable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

open Slice

/-- At positive width the kernel inherits the same two-vertex bound. -/
theorem magneticPair_kernel_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing),
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2),
        let v := (Real.sqrt 2 * t.val) • faceDirection j s
        let X := fun Y : Config 2 (n+1) =>
          K (n+2) (Fin.cons i (Fin.cons i l)) (Insertion.pairConfig v (Y 0, Fin.tail Y))
        AEStronglyMeasurable X volume ∧
          ∀ᵐ Y, |t.val ^ p * X Y| ≤ C * TwoPointRow.product p v Y := by
  obtain ⟨C, hC, hc⟩ := magneticPair_uniform hν hS h hp n
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with t ht l j s i
  let F := fun (R : ℕ+) (Y : Config 2 (n+1)) =>
    magneticPair ν z t R l j s i (indices (ratioMesh t R) Y)
  have hm (R) : Measurable (F R) :=
    (measurable_of_countable (magneticPair ν z t R l j s i)).comp (measurable_indices _)
  have hl := magneticPair_tendsto hν hS h t l j s i
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun R => (hm R).aestronglyMeasurable) hl, ?_⟩
  filter_upwards [hl, ae_all_iff.mpr (fun R => ht R l j s i)] with Y hY hb
  exact le_of_tendsto ((hY.const_mul (t.val ^ p)).abs) (Eventually.of_forall hb)

/-- Uniform integral bound for the continuum word. A cutoff is allowed to
depend on all positions in the word. -/
theorem magneticPair_kernel_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    {L : Set (Config 2 (n+1))} (hL : IsCompact L) (hd : 0 ≤ d) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), 0 < u →
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2) (w : Config 2 (n+1) → ℝ),
        AEStronglyMeasurable w volume →
        (∀ Y, w Y ≠ 0 → Y ∈ L ∧ |w Y| ≤ U ∧ NearPair (d*u) Y) →
        let v := (Real.sqrt 2 * t.val) • faceDirection j s
        let F := fun Y => w Y *
          K (n+2) (Fin.cons i (Fin.cons i l)) (Insertion.pairConfig v (Y 0, Fin.tail Y))
        Integrable F ∧ |t.val ^ p * ∫ Y, F Y| ≤ C * u ^ (6 - 2*p) := by
  obtain ⟨C, hC, hc⟩ := magneticPair_kernel_uniform hν hS h hp n
  have hpos : 0 < p := by linarith [h.lower]
  have hg : 0 ≤ U * C := mul_nonneg hU hC.le
  obtain ⟨D, hD, hb⟩ := pair_cost hpos hp' hL hd hg
  refine ⟨D,hD,?_⟩
  filter_upwards [hc] with t ht u hu l j s i w hm hw
  intro v F
  let r := (d+2)*u
  have hi : IntegrableOn (TwoPointRow.product p v) L :=
    (twoVertex_integrable hpos hp' v n).integrableOn_isCompact hL
  have hf : AEStronglyMeasurable (fun Y => t.val ^ p * F Y) volume :=
    aestronglyMeasurable_const.mul (hm.mul (ht l j s i).1)
  have hh : ∀ᵐ Y, t.val ^ p * F Y ≠ 0 → (∃ ij, Y ∈ pairRegion L r ij) ∧
      |t.val ^ p * F Y| ≤ U * C * TwoPointRow.product p v Y := by
    filter_upwards [(ht l j s i).2] with Y hY hne
    obtain ⟨hZ, hw', k, m, hkm, hk, hm'⟩ :=
      hw Y (ne_zero_and_ne_zero_of_mul (ne_zero_and_ne_zero_of_mul hne).2).1
    have hr : d*u ≤ r := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num)) hu.le
    refine ⟨⟨⟨(k,m),hkm⟩, hZ, hk.trans hr, hm'.trans hr⟩, ?_⟩
    unfold F
    rw [mul_left_comm, abs_mul, mul_assoc]
    exact mul_le_mul hw' hY (abs_nonneg _) hU
  obtain ⟨hi',hle⟩ := integral_cover hf (pairRegion L r) (pairRegion_measurable hL r)
    (fun Y => U * C * TwoPointRow.product p v Y)
    (fun Y => mul_nonneg hg (TwoPointRow.product_nonneg _ _ Y))
    (fun ij => (hi.mono_set (show pairRegion L r ij ⊆ L from fun _ hY => hY.1)).const_mul _) hh
  constructor
  · have hne := (Real.rpow_pos_of_pos t.property p).ne'
    simpa only [inv_mul_cancel_left₀ hne] using hi'.const_mul (t.val ^ p)⁻¹
  · rw [← integral_const_mul, ← Real.norm_eq_abs]
    simp only [← Real.norm_eq_abs] at hle
    exact (norm_integral_le_integral_norm _).trans (hle.trans (hb v u hu))

/-- The continuum estimate allows contact radii below the width as well. -/
theorem magneticSplit_near_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), 0 < u →
      ∀ m : Config 2 (n+1) → ℝ, AEStronglyMeasurable m volume → (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → NearPair (d*u) Y) →
        |∫ q : Point 2 × Config 2 n, m (Fin.cons q.1 q.2) *
          magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q| ≤
            C * (t.val ^ (2*Δ - 3 - p) * u ^ (6 - 2*p)) := by
  obtain ⟨L, U, hL, hU, hw⟩ := testWeight_window hf hA
  obtain ⟨C, hC, hc⟩ := magneticPair_kernel_near hν hS h hp hp' hL hd hU
  obtain ⟨D, hD, hsum⟩ := Slice.sum_bound Δ B p C n
  refine ⟨D,hD,?_⟩
  filter_upwards [hc] with t ht u hu m hm hb hn
  have hterm (l b j s i) : Integrable (splitTerm K t f A m l b j s i) ∧
      |t.val ^ p * ∫ Y, splitTerm K t f A m l b j s i Y| ≤ C * u ^ (6 - 2*p) := by
    apply ht u hu l j s i (testWeight f A m l b)
    · have hv := continuous_testWeight hA (continuous_const (y := (1 : ℝ))) f l b
      simpa only [Pi.mul_def, testWeight, one_mul] using!
        hm.mul (hv.aestronglyMeasurable (μ := volume))
    · intro Y hY
      obtain ⟨h1, h2, h3⟩ := hw m l b Y (hb Y) hY
      exact ⟨h1, h2, hn Y h3⟩
  rw [splitIntegral_eq_sum_of_integrable B t hA (fun l b j s i => (hterm l b j s i).1)]
  apply hsum t u hu.le
  exact fun l b j s i => (hterm l b j s i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
