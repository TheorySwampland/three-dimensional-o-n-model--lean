module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Pair

/-!
# The lattice pair integrated on the double contact region

The two localized spectator rows supply the small factor uniformly
in the displacement. All other rows use the same compact observation
region, independently of the mesh and the site colors.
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

variable {n : ℕ} {L : Set (Config 2 (n+1))} {d U : ℝ}
open Slice

/-- The total cost of the finite cover only depends on the observation
window, the majorant and the radius factor. -/
theorem Slice.pair_cost {C : ℝ} (hpos : 0 < p) (hp' : p < 3)
    {L' : Set (Config 2 (n+1))} (hL' : IsCompact L') (hd : 0 ≤ d) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (v : Point 2) (u : ℝ), 0 < u →
      (∑ ij, ∫ Y in pairRegion L' ((d+2)*u) ij, C * TwoPointRow.product p v Y) ≤
        D * u ^ (6 - 2*p) := by
  have hD : ∀ ij : PairIndex n, ∃ D : ℝ, 0 < D ∧ ∀ (v : Point 2) (r : ℝ), 0 < r →
      (∫ Y in pairRegion L' r ij, TwoPointRow.product p v Y) ≤ D * r ^ (6 - 2*p) :=
    fun ij => twoVertex_pair_bound hpos hp' hL' ij.property
  choose D hD' hpair' using hD
  let B := fun ij => C *  (D ij * (d+2) ^ (6 - 2*p))
  have hB : 0 ≤ ∑ ij, B ij := Finset.sum_nonneg fun ij _ => by
    have := hD' ij
    unfold B
    positivity
  refine ⟨(∑ ij, B ij) + 1, by positivity, ?_⟩
  intro v u hu'
  let r := (d+2)*u
  have hr : 0 < r := mul_pos (by positivity) hu'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg hu'.le _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ij _ => ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hpair' ij v r hr) hC).trans_eq ?_
  rw [show r = (d+2)*u from rfl, Real.mul_rpow (by positivity) hu'.le]
  simp only [B, mul_assoc]

/-- Uniform two-spectator localization, including discontinuous cutoffs. -/
theorem magneticPair_grid_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    (hL : IsCompact L) (hd : 0 ≤ d) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), t.val ≤ u → ∀ R : ℕ+,
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2) (w : Config 2 (n+1) → ℝ),
        (∀ Y, w Y ≠ 0 → Y ∈ L ∧ |w Y| ≤ U ∧ NearPair (d*u) Y) →
        |t.val ^ p * gridSum (ratioMesh t R) w (magneticPair ν z t R l j s i)| ≤
          C * u ^ (6 - 2*p) := by
  obtain ⟨L', hL', hthick⟩ := sample_nearPair hL
  obtain ⟨C, hC, hc⟩ := magneticPair_uniform hν hS h hp n
  have hpos : 0 < p := by linarith [h.lower]
  have hg : 0 ≤ U * C := mul_nonneg hU hC.le
  obtain ⟨D,hD,hb⟩ := pair_cost hpos hp' hL' hd hg
  refine ⟨D,hD,?_⟩
  filter_upwards [hc, eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with t ht h1 u htu R l j s i w hw
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  have hu' := t.property.trans_le htu
  let r := (d+2)*u
  have hi : IntegrableOn (TwoPointRow.product p v) L' :=
    (twoVertex_integrable hpos hp' v n).integrableOn_isCompact hL'
  refine (gridSum_cover (ratioMesh t R) (t.val ^ p) w (magneticPair ν z t R l j s i)
    (pairRegion L' r) (pairRegion_measurable hL' r)
    (fun Y => U * C * TwoPointRow.product p v Y)
    (fun Y => mul_nonneg hg (TwoPointRow.product_nonneg _ _ Y))
    (fun ij => (hi.mono_set (show pairRegion L' r ij ⊆ L' from fun _ hY => hY.1)).const_mul _) ?_).trans (hb v u hu')
  · filter_upwards [ht R l j s i] with Y hY hne
    obtain ⟨hZ,hu,hn⟩ := hw _ hne
    refine ⟨hthick t h1 R Y d u htu hZ hn, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul hu hY (abs_nonneg _) hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
