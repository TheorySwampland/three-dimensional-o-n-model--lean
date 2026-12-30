module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The raw score has zero pairing with a wall test. Removing the clipping
in the posterior comparison costs just two second-moment tails. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {i : I} {b : Axis} {A : Finset Site} {L a B : ℝ}

private theorem weighted_zero (S : I × Fin 2 → Observable)
    (hv : ∀ j, Integrable (V i b j) ν.toMeasure) (hx : WallTest r X) :
    (∫ p, rawScore S V i b p * X p.1 ∂ν.toMeasure.prod (Grid.noise I)) = 0 := by
  let W (i : I) (b : Axis) (j : Fin 2) := fun σ => V i b j σ * X σ
  have hw (j) : Integrable (W i b j) ν.toMeasure :=
    (hv j).mul_bdd hx.measurable.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hx.unit σ)
  have hz : (∫ p, rawScore S W i b p ∂ν.toMeasure.prod (Grid.noise I)) = 0 :=
    (raw_score (S := S) hw).2
  rw [← hz]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [rawScore_eq,W,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

private theorem unclip {x y z v : ℝ} (hL : 0 < L) (hv : |v| ≤ 1) :
    x*v - y*v ≤ (Trim.clip L x-z)*v + (x^2/L + |y-z|) := by
  have h₁ : (x-Trim.clip L x)*v ≤ x^2/L := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (clip_error_sq hL x)
  have h₂ : (z-y)*v ≤ |y-z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) hv
  linarith only [h₁,h₂]

private theorem lower (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) (hB : 1 ≤ B)
    (hS : ∀ u, Posterior.Controlled ν a B (S u))
    (hV : ∀ i b j, Posterior.Controlled ν a B (V i b j))
    (hs : DependsOn (record S V i b) (A : Set Site)) (hx : WallTest r X) (hL : 0 < L) :
    -(∫ p, sampledScore ν S V i b p * X p.1 ∂ν.toMeasure.prod (Grid.noise I)) ≤
      L * Endpoint.tv ν S A (cubeWall r) + 2 * speedSq ν V i b / L := by
  let μ := ν.toMeasure.prod (Grid.noise I)
  have hSm := fun u => (hS u).measurable
  have hVm := fun i b j => (hV i b j).measurable
  have hVs := fun j => (hV i b j).integrable_sq
  have hVi := fun j => ((hV i b j).window ha hB).integrable
  have hpost := sampledScore_control (S := S) (i := i) (b := b) hSm hVm hVs (by
    intro y
    refine integrable_finsetSum _ fun j _ => ?_
    simp only [sub_mul]
    exact ((hVi j).const_mul _).sub (((hS _).window ha hB).mul ((hV i b j).window ha hB)).integrable)
  let F := rawScore S V i b
  let G := sampledScore ν S V i b
  let D := clipMean (scoreLaw ν S V i b) L
  have hF : Integrable F μ := (raw_score (S := S) hVi).1
  have hFm : Measurable F := (measurable_raw_test hSm hVm i b).comp
    (measurable_fst.prodMk (measurable_output hSm))
  obtain ⟨hi,he⟩ := integral_rawScore_sq S hVs (hVm i b)
  have hX {Z : SpinConfiguration 2 × (I × Fin 2 → ℝ) → ℝ} (hZ : Integrable Z μ) :
      Integrable (fun p => Z p * X p.1) μ :=
    hZ.mul_bdd (hx.measurable.comp measurable_fst).aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hx.unit _)
  have hc : Integrable (fun p => Trim.clip L (F p) - D p) μ :=
    (((clip_test hL.le).comp hFm).integrable μ).sub ((hpost.clipped hL.le).integrable μ)
  obtain ⟨hj,hj'⟩ := hpost.error L hL
  have h := integral_mono ((hX hF).sub (hX hpost.integrable))
    ((hX hc).add ((hi.div_const L).add hj)) (fun p => unclip hL (hx.unit p.1))
  rw [integral_sub' (hX hF) (hX hpost.integrable),integral_add' (hX hc) ((hi.div_const L).add hj),
    integral_add' (hi.div_const L) hj,integral_div,he] at h
  have hz : (∫ p, F p * X p.1 ∂μ) = 0 := weighted_zero S hVi hx
  rw [hz,zero_sub] at h
  exact h.trans (add_le_add (clipped_contrast hν hSm hVm hs hx hL)
    ((add_le_add le_rfl hj').trans_eq (by unfold speedSq; ring)))

/-- A normalized score on the full table tested by an arbitrary bounded function of the wall. -/
theorem paired (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) (hB : 1 ≤ B)
    (hS : ∀ u, Posterior.Controlled ν a B (S u))
    (hV : ∀ i b j, Posterior.Controlled ν a B (V i b j))
    (hs : DependsOn (record S V i b) (A : Set Site)) (hx : WallTest r X) (hL : 0 < L) :
    |∫ p, sampledScore ν S V i b p * X p.1 ∂ν.toMeasure.prod (Grid.noise I)| ≤
      L * Endpoint.tv ν S A (cubeWall r) + 2 * speedSq ν V i b / L := by
  have hn : WallTest r (-X) := ⟨hx.measurable.neg,fun _ _ e => congrArg Neg.neg (hx.support e),
    fun σ => by rw [Pi.neg_apply,abs_neg]; exact hx.unit σ⟩
  have h := lower hν ha hB hS hV hs hn hL
  simp only [Pi.neg_apply,mul_neg,integral_neg,neg_neg] at h
  exact abs_le.mpr ⟨neg_le.mp (lower hν ha hB hS hV hs hx hL),h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
