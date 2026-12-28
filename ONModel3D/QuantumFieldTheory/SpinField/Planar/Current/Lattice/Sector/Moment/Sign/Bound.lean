module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign.Volume

/-!
# The square of the one-color response

Two bounded readings, each odd in both colors, at two separated ends of a
finite volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign

open Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Band.Sign
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate

variable {X Y : Observable} {Ω S T : Finset Site} {δ M N : ℝ}

private theorem integral_law {F : Observable} (hF : Measurable F) :
    (∫ ω, F ω ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure) =
      (∫ u, F (fillRegion Ω (exterior 0) u) * ONModel3D.weight betaChi Ω 0 u ∂reference 2 Ω) /
        ∫ u, ONModel3D.weight betaChi Ω 0 u ∂reference 2 Ω := by
  rw [volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill Ω (exterior 0)).measurable.aemeasurable hF.aestronglyMeasurable,
    integral_patternLaw]
  rfl

theorem crossed_pair (hX : Crossed X) (hY : Crossed Y)
    (hx : Measurable X) (hy : Measurable Y) (hM : ∀ ω, |X ω| ≤ M) (hN : ∀ ω, |Y ω| ≤ N)
    (hs : DependsOn X (S : Set Site)) (ht : DependsOn Y (T : Set Site))
    (hS : S ⊆ Ω) (hT : T ⊆ Ω) (hd : Disjoint S T) (hS' : S.Nonempty) (hT' : T.Nonempty)
    (hδ : 0 ≤ δ) (hc : Angle.UniformCross Ω S T δ) :
    |∫ ω, X ω * Y ω ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure| ≤
      (2 * δ)^2 * (M * N) := by
  obtain ⟨a, ha⟩ := hS'
  obtain ⟨b, hb⟩ := hT'
  let a' : ↥Ω := ⟨a, hS ha⟩
  let b' : ↥Ω := ⟨b, hT hb⟩
  have ha' : a' ∈ region Ω S := mem_region.mpr ha
  have hb' : b' ∈ region Ω T := mem_region.mpr hb
  have hd' := region_disjoint (Ω := Ω) hd
  let π := collapse (region Ω S) (region Ω T) a' b'
  let J : ↥(XY.Current.internalBonds Ω) → ℝ := fun _ => betaChi
  have hJ : 0 ≤ J := fun _ => Threshold.betaChi_pos.le
  let c := (Fintype.card (↥Ω → Bool) : ℝ)
  have hc₀ : 0 < c := by unfold c; positivity
  let P (u : Pattern 2 Ω) := fillRegion Ω (exterior 0) u
  let w (u : Pattern 2 Ω) := ONModel3D.weight betaChi Ω 0 u
  let Z := ∫ u, w u ∂reference 2 Ω
  have hZ : 0 < Z := StatisticalMechanics.partition_pos _ _ _
  have hw : Continuous w := StatisticalMechanics.continuous_weight betaChi Ω 0
  have hw' : Integrable w (reference 2 Ω) := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP : Measurable P := (continuous_fill Ω (exterior 0)).measurable
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (exterior 0))
  have hi : Integrable (fun u => X (P u) * Y (P u) * w u) (reference 2 Ω) := by
    refine hw'.bdd_mul (c := M * N) ((hx.comp hP).mul (hy.comp hP)).aestronglyMeasurable
      (.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_mul _ _).trans_le (mul_le_mul (hM _) (hN _) (abs_nonneg _) hM₀)
  let A := weight (Angle.start Ω) (Angle.stop Ω) J
  let B := fun v => A v * (pairAt (region Ω S) (region Ω T) (Angle.start Ω) (Angle.stop Ω) J a' b' v *
    pairAt (region Ω S) (region Ω T) (Angle.start Ω) (Angle.stop Ω) J a' b' (otherBlock v))
  have hA : Continuous A := continuous_weight
  have hB : Continuous B := hA.mul (continuous_pairAt.mul
    (continuous_pairAt.comp continuous_otherBlock))
  have hq := squaredField_preserving ↥Ω
  have hmean {F : (↥Ω → unitInterval) → ℝ} (hF : Continuous F) :
      (∫ u, F (squaredField u) ∂reference 2 Ω) = mean F := by
    rw [mean, ← hq.map_eq, integral_map hq.aemeasurable hF.aestronglyMeasurable]
  have hz : c * (c * Z) = mean A := by
    rw [← hmean hA, spread hw']
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [w, turn_weight, signs, ← Finset.sum_mul_sum]
    simp only [A, weight, signPartition, numerator, monomial_zero, mul_one, J]
  have hpoint (u : Pattern 2 Ω) :
      |∑ σ, ∑ τ, X (P (turn u σ τ)) * Y (P (turn u σ τ)) * w (turn u σ τ)| ≤
        M * N * B (squaredField u) := by
    have h := two_color π (Angle.start Ω) (Angle.stop Ω)
      (bondStrength_nonneg (Angle.start Ω) (Angle.stop Ω) hJ (squaredField u))
      (bondStrength_nonneg (Angle.start Ω) (Angle.stop Ω) hJ (otherBlock (squaredField u))) (a := a') (b := b')
      (F := fun σ τ => X (P (turn u σ τ))) (G := fun σ τ => Y (P (turn u σ τ)))
      (hX.collapse hs hS (fun v hv => ite_eq_left (mem_region.mpr hv)) u)
      (hY.collapse ht hT (fun v hv => (ite_eq_right (Finset.disjoint_right.mp hd'
        (mem_region.mpr hv))).trans (ite_eq_left (mem_region.mpr hv))) u)
      (fun _ _ => hM _) (fun _ _ => hN _)
    simp only [w, turn_weight, signs]
    refine h.trans_eq ?_
    simp only [B, A, weight, signPartition, pairAt, π]
    ring
  have hn : |∫ u, X (P u) * Y (P u) * w u ∂reference 2 Ω| ≤ (2 * δ)^2 * (M * N) * Z := by
    refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (a := c) ?_ hc₀) hc₀
    calc
      _ = |c * (c * ∫ u, X (P u) * Y (P u) * w u ∂reference 2 Ω)| := by
        rw [abs_mul, abs_mul, abs_of_pos hc₀]
      _ ≤ ∫ u, M * N * B (squaredField u) ∂reference 2 Ω := by
        rw [spread hi]
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (.of_forall fun _ => abs_nonneg _) ?_ (.of_forall hpoint))
        exact ((continuous_const.mul (hB.comp (continuous_pi fun i =>
          continuous_squaredAmplitude.comp (continuous_apply i)))).integrable_of_hasCompactSupport
            (.of_compactSpace _))
      _ = M * N * mean B := by rw [integral_const_mul, hmean hB]
      _ ≤ M * N * ((2 * δ)^2 * mean A) := by
        refine mul_le_mul_of_nonneg_left (both_mean hd' ha' hb' hJ hδ fun t h => ?_)
          (mul_nonneg hM₀ ((abs_nonneg _).trans (hN (exterior 0))))
        rw [Angle.pinField_region, Angle.pinField_region]
        exact hc t h
      _ = c * (c * ((2 * δ)^2 * (M * N) * Z)) := by rw [← hz]; ring
  have he := integral_law (Ω := Ω) (hx.mul hy)
  simp only [Pi.mul_apply] at he
  rw [he, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign
end
