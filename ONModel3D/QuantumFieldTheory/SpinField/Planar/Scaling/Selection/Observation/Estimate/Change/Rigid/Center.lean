module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Stokes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Center

/-! # The centered marked translation estimate for a physical Stokes motion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local

open Discrete.Common
open Report.External (extend product variation center)
open Selection.Observation.Estimate.Ward.Detector (marks)
open Mesh.Chain (translation)

variable {I : Type} [Fintype I] {T : Grid.Table I} {z : Spacing → Spacing}
    {b : Spacing} {h a B E w D R G K : ℝ} {ν : Grid.Law} {m : ℕ}
    {x v : Fin m → Point 2} {l : Fin m → Fin 2}
    {u : Set (Point 2)} {A : Stokes.Potential}

/-- Translate the actual marked word and compare it with the sum of
the unmarked centered cells. -/
theorem Design.centered (ht : Design (extend T z b h x) ν b u (marks I l)
      h a B (center ν z b h x l) D R w E G)
    (hG : 0 ≤ G) (hK : 0 < K)
    (ha : ∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K)
    (hV : ∀ j, (extend T z b h x).pos j ∉ u → Stokes.motion A ((extend T z b h x).pos j) = 0)
    (hH : ∀ j k, (extend T z b h x).pos j ∉ u → (extend T z b h x).pos k ∉ u →
      Stokes.cutLine A ((extend T z b h x).pos j) ((extend T z b h x).pos k) = 0)
    (P : Report.Plan (extend T z b h x) (Stokes.motion A) (Stokes.cutLine A) w)
    (hp : ∀ i, Paid ν b h E (P i)) (hd : ∀ i, (P i).Clear (marks I l))
    (hv : ∀ i, Stokes.motion A (x i) = translation (v i)) :
    (h ^ 4) ^ m * |(∑ i, ∫ σ, Report.External.variation z b h x l v i σ ∂ν.toMeasure) -
        ∑ i, (P i).value ν (product z b h x l)| ≤
      budget h a B (center ν z b h x l) m D R (18*K) (6*K) E G := by
  obtain ⟨hl,hk⟩ := stokes_bound ht.radius hK ha
  obtain ⟨j,k,_,hr,hb⟩ := ht.totalPrice hG (by positivity : 0 ≤ 18*K)
    (by positivity : 0 ≤ 6*K) (Stokes.cutLine_swap A) hV hH hl
    (fun _ _ => hk _ _) P hp
  exact (Report.External.centered P ht.bounds ht.spacing ht.rate ht.envelope
    (Stokes.cutLine_swap A) hd hv j k hr).trans hb

def centerCost (a B : ℝ) (m : ℕ) : ℝ := 1 + m * momentCost a B m

private theorem word_le (f : Fin m → ℝ) :
    |∏ i, f i| ≤ 1 + ∑ i, |f i| ^ m := by
  cases isEmpty_or_nonempty (Fin m)
  · simp
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) Finset.univ_nonempty
  have hp : |∏ j, f j| ≤ |f i| ^ m := by
    rw [Finset.abs_prod, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hi
  exact hp.trans ((Finset.single_le_sum (f := fun j => |f j| ^ m)
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

omit [Fintype I] in
theorem center_le (ht : Bounds ν h a B (extend T z b h x))
    (ha : 0 < a) (hB : 1 ≤ B) (l : Fin m → Fin 2) :
    |center ν z b h x l| ≤ centerCost a B m := by
  let U := extend T z b h x
  let f (σ : SpinConfiguration 2) (i : Fin m) := U.signal (marks I l i) σ
  have he : center ν z b h x l = ∫ σ, ∏ i, f σ i ∂ν.toMeasure := by
    rw [center, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ =>
      (Report.External.product_eq T z b h x l σ).symm)
  have hm (i) := (ht.signal (marks I l i)).abs_moment ha hB m
  have hi : Integrable (fun σ => ∑ i, |f σ i| ^ m) ν.toMeasure :=
    integrable_finsetSum _ fun i _ => (hm i).1
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).add hi)
    (.of_forall fun σ => ?_)).trans ?_
  · simpa only [Real.norm_eq_abs, Pi.add_apply] using word_le (f σ)
  rw [integral_add' (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => (hm i).1)]
  exact add_le_add le_rfl (by simpa only [Fintype.card_fin] using
    Response.Price.sum_uniform (fun i => (hm i).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
