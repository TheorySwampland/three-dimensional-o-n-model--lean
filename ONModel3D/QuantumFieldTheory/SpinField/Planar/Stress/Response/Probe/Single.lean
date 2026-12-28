module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Cost

/-! Single-site posterior derivatives in physical and dimensionless
coordinates. Their squared norm is covered by the same price as the
higher mixed derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Chain.Detector (joint)


open ProbabilityTheory
open Mesh.Root (Trim)

section

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I}
    {h a B : ℝ}

def unitOne (ν : Grid.Law) (T : Grid.Table I) (h : ℝ)
    (i : I) (d : Axis) (p : Sample I) : ℝ :=
  sampledScore ν T.signal (normal T h).velocity i d p

theorem normal_one (ν : Grid.Law) (T : Grid.Table I) (h : ℝ)
    (i : I) (d : Axis) (p : Sample I) :
    unitOne ν T h i d p = Chain.cost h d * sampledScore ν T.signal T.velocity i d p := by
  let y := output T.signal p
  exact relabel_posterior (τ := MeasurableEquiv.refl _) (f := Equiv.refl _)
    (R := T.signal) (S := T.signal) (y := y) (z := y)
    (X := score T.signal T.velocity y i d) (Y := score T.signal (normal T h).velocity y i d)
    (a := Chain.cost h d) (MeasurePreserving.id _) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun σ => by
      simp only [normal, score, Pi.smul_apply, smul_eq_mul, MeasurableEquiv.refl_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

private theorem one_cost (ha : 0 < a) (hB : 1 ≤ B) : scoreCost a B 1 ≤ mixedCost a B := by
  have hm := momentCost_pos ha hB (2*1)
  have h₁ : 1 ≤ scoreCost a B 1 := by
    dsimp only [scoreCost]
    norm_num at hm ⊢
    linarith
  have h₂ := scoreCost_pos ha hB 2
  have h₃ := scoreCost_pos ha hB 3
  dsimp only [mixedCost]
  exact (le_self_pow₀ h₁ (by norm_num : (2:ℕ) ≠ 0)).trans
    ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem Bounds.single_square (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (i : I) (d : Axis) :
    Cluster.Square (joint ν I).toMeasure (unitOne ν T h i d) (mixedPrice a B I) := by
  have hs := fun j => (ht.signal j).measurable
  have hv := fun j d c => (ht.velocity j d c).measurable
  have hm : Measurable (unitOne ν T h i d) := sampledScore_measurable ν hs hv i d
  refine square_le (Cluster.scale_square ha hB ht.signal) hm (D := mixedCost a B) ?_
  intro p
  let y := output T.signal p
  rw [abs_of_nonneg (pow_nonneg (size_pos y).le 3)]
  have he := (score_bound ha hB ht.signal ht.velocity y i d 1).abs_posterior_le hs
  rw [pow_one] at he
  exact he.trans (mul_le_mul (one_cost ha hB) (le_self_pow₀ (one_le_size y)
    (by norm_num : (3:ℕ) ≠ 0)) (size_pos y).le (mixedCost_pos ha hB).le)

end

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J}
    {e : J ↪ I ⊕ Fin 2} {h a B M : ℝ}

def gapOne (ν : Grid.Law) (h : ℝ) (T : Grid.Table (I ⊕ Fin 2)) (U : Grid.Table J)
    (e : J ↪ I ⊕ Fin 2) (i : J) (d : Axis) (p : Sample (I ⊕ Fin 2)) : ℝ :=
  unitOne ν T h (e i) d p - unitOne ν U h i d (Trim.restrict e p)

theorem gapOne_abs (ht : Bounds ν h a B T) (he : Trim T U e M)
    (ha : 0 < a) (hB : 1 ≤ B) (i : J) (d : Axis) :
    (∫ p, |gapOne ν h T U e i d p| ∂(joint ν (I ⊕ Fin 2)).toMeasure) ≤
      Trim.meanPrice (I ⊕ Fin 2) J a B
        (Trim.variation (normal T h) (normal U h) e ν (fun _ : Fin 1 => i) (fun _ => d)) := by
  let l : Fin 1 → I ⊕ Fin 2 := fun _ => e i
  let r : Fin 1 → J := fun _ => i
  let b : Fin 1 → Axis := fun _ => d
  have hu := ht.trim he
  have hs := fun j => (ht.signal j).measurable
  have hv := fun j b c => (ht.velocity j b c).measurable
  have hs' := fun j => (hu.signal j).measurable
  have hv' := fun j b c => (hu.velocity j b c).measurable
  have hp := Trim.preserving_restrict ν e
  have hg := Cluster.gap_test ν ν hs hv hs' hv' (measurable_output hs)
    ((measurable_output hs').comp hp.measurable) l r b b
  have hsizes := (Cluster.scale_square ha hB ht.signal).max_pair
    ((Cluster.scale_square ha hB hu.signal).comap hp)
  refine Cluster.average ha hB (D := Grid.dimension (I ⊕ Fin 2) + Grid.dimension J)
    (hsizes.mono ?_) hg.1 (hg.integrable _) (fun _ => tvDist_nonneg) ?_
  · have h₁ := Grid.dimension_pos (I ⊕ Fin 2)
    have h₂ := Grid.dimension_pos J
    have h₃ := Cluster.scaleCost_pos ha hB
    rw [two_mul, add_mul]
    gcongr
    · exact le_add_of_nonneg_right h₂.le
    · exact le_add_of_nonneg_left h₁.le
  filter_upwards with p
  let y := output T.signal p
  let z := output U.signal (Trim.restrict e p)
  have hh : ∀ j c, y (l j,c) = z (r j,c) := fun _ c => he.report p.1 p.2 i c
  rcases le_total (size y) (size z) with hl | hl
  · rw [max_eq_right (pow_le_pow_left₀ (size_pos y).le hl 3)]
    exact score_gap (y := y) (z := z) (i := l) (j := r) (R := size z) ha hB ht hu hl le_rfl b hh
  · rw [max_eq_left (pow_le_pow_left₀ (size_pos z).le hl 3)]
    exact score_gap (y := y) (z := z) (i := l) (j := r) (R := size y) ha hB ht hu le_rfl hl b hh

abbrev onePrice (I J : Type) [Fintype I] [Fintype J] (a B c E : ℝ) : ℝ :=
  gapPrice I J a B c E

theorem gapOne_weighted (ht : Bounds ν h a B T) (he : Trim T U e M)
    (ha : 0 < a) (hB : 1 ≤ B) (i : J) (d : Axis) (c : ℝ) :
    Chain.MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => gapOne ν h T U e i d p * (product T p - c))
      (onePrice (I ⊕ Fin 2) J a B c
        (Trim.variation (normal T h) (normal U h) e ν (fun _ : Fin 1 => i) (fun _ => d))) := by
  have hf : Cluster.Square (joint ν (I ⊕ Fin 2)).toMeasure (gapOne ν h T U e i d)
      (2 * (mixedPrice a B (I ⊕ Fin 2) + mixedPrice a B J)) :=
    square_sub (ht.single_square ha hB (e i) d)
      (((ht.trim he).single_square ha hB i d).comap (Trim.preserving_restrict ν e))
  have hi := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hf.integrable
  exact ⟨hi.integrable_mul (ht.product_two ha hB c),
    weighted_abs hf (ht.product_square ha hB c) (gapOne_abs ht he ha hB i d)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
