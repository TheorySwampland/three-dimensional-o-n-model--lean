module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Opposite

/-! The vectors on the plane at height zero are conditional
expectations of the actual cuts. Their Gram pairing equals the free
expectation of a single composed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open NonGaussian (betaChi)
open Transfer (plane)
open Positive.Opposite (reverse turn)
open Wall (Observable predict vacuum)
open FixedCenter.Large.Projection (lift inner_lift)

namespace Kernel

variable {I : Type} [Fintype I] (J K : Kernel I)

def multiply : Kernel I where
  value z := ∫ x, J.value (z.1,x) * K.value (x,z.2) ∂prior I
  continuous := by
    refine continuous_integral ?_
    exact (J.continuous.comp ((continuous_fst.fst).prodMk continuous_snd)).mul
      (K.continuous.comp (continuous_snd.prodMk (continuous_fst.snd)))
  positive z := integral_nonneg fun x =>
    mul_nonneg (J.positive (z.1,x)) (K.positive (x,z.2))

theorem multiply_action {f : Config I → ℝ} (hf : Continuous f) (x : Config I) :
    (J.multiply K).act f x = J.act (K.act f) x := by
  let F (z y : Config I) := J.value (x,y) * K.value (y,z) * f z
  have h : Continuous (uncurry F) := ((J.continuous.comp
    (continuous_const.prodMk continuous_snd)).mul (K.continuous.comp continuous_swap)).mul
      (hf.comp continuous_fst)
  refine Eq.trans ?_ ((swap (f := F) h).trans ?_)
  · refine integral_congr_ae (.of_forall fun z => ?_)
    exact (integral_mul_const (f z) (fun y => J.value (x,y) * K.value (y,z))).symm
  · refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [act]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_assoc _ _ _)

theorem swap_action {f g : Config I → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, (transpose J).act f x * g x ∂prior I) =
      ∫ y, f y * J.act g y ∂prior I := by
  let F (x y : Config I) := J.value (y,x) * f y * g x
  have h : Continuous (uncurry F) :=
    ((J.continuous.comp continuous_swap).mul (hf.comp continuous_snd)).mul (hg.comp continuous_fst)
  refine Eq.trans ?_ ((swap (f := F) h).trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    exact (integral_mul_const (g x) (fun y => J.value (y,x) * f y)).symm
  · refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [act]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [F]
    ring

end Kernel

theorem Implements.multiply {I : Type} [Fintype I] {K J : Kernel I} {S T : Plane I →L[ℝ] Plane I}
    (hs : Implements J S) (ht : Implements K T) :
    Implements (J.multiply K) (S.comp T) := by
  intro f
  rw [ContinuousLinearMap.comp_apply,ht f,hs]
  refine congrArg lift (ContinuousMap.ext fun x => ?_)
  exact (J.multiply_action K f.continuous x).symm

namespace Gram

variable {h : ℕ} (K J : Kernel ↥(square h))

private theorem fill_reverse (σ : SpinConfiguration 2) (x : Config ↥(square h)) :
    reverse (read h J) (fillRegion (square h) σ x) =
      J.act (Square.column h (turn σ)) x / Square.column h (turn σ) x := by
  change read h J (turn (fillRegion (square h) σ x)) = _
  rw [Opposite.turn_fill,Square.read_fill]

private theorem density (hh : 1 ≤ h) (σ : SpinConfiguration 2) :
    ∃ c : ℝ, ∀ x, Square.density h σ x =
      c * (Square.column h σ x * Square.column h (turn σ) x) := by
  let u := project h σ ∘ embed h
  refine ⟨Square.density h σ u / (Square.column h σ u * Square.column h (turn σ) u),fun x => ?_⟩
  have he := Opposite.cross hh σ x u
  have h₁ := Square.column_pos h σ u
  have h₂ := Square.column_pos h σ x
  have h₃ := Square.column_pos h (turn σ) u
  field_simp at he ⊢
  linarith only [he]

theorem resampled (hh : 1 ≤ h) :
    predict (square h) (read h K * reverse (read h J)) =
      predict (square h) (read h ((transpose J).multiply K)) := by
  refine ContinuousMap.ext fun σ => ?_
  let A := Square.column h σ
  let B := Square.column h (turn σ)
  let S := (transpose J).multiply K
  obtain ⟨c,hc⟩ := density hh σ
  change (∫ x, read h K (fillRegion (square h) σ x) *
      reverse (read h J) (fillRegion (square h) σ x) * Square.density h σ x ∂prior ↥(square h)) /
      Square.mass h σ = (∫ x, read h S (fillRegion (square h) σ x) *
        Square.density h σ x ∂prior ↥(square h)) / Square.mass h σ
  refine congrArg (· / Square.mass h σ) ?_
  calc
    _ = ∫ x, c * (K.act A x * J.act B x) ∂prior ↥(square h) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only [A,B]
      rw [Square.read_fill,fill_reverse,hc]
      have hp := Square.column_pos h σ x
      have hq := Square.column_pos h (turn σ) x
      field_simp
    _ = ∫ x, c * (S.act A x * B x) ∂prior ↥(square h) := by
      simp_rw [integral_const_mul,S,Kernel.multiply_action _ _ A.continuous]
      exact congrArg (c * ·) (J.swap_action (K.cont_act A.continuous) B.continuous).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only [A,B]
      rw [Square.read_fill,hc]
      have hp := Square.column_pos h σ x
      field_simp

private theorem reverse_sq :
    (∫ σ, read h K σ * reverse (read h J) σ ∂vacuum) =
      ∫ σ, Stiffness.Markov.given Transfer.law (plane 0) (read h K) σ *
        Stiffness.Markov.given Transfer.law (plane 0) (read h J) σ ∂vacuum := by
  have hm (X : Observable) : MemLp X 2 vacuum :=
    MemLp.of_bound X.continuous.aestronglyMeasurable ‖X‖ (.of_forall X.norm_coe_le_norm)
  have ht := Stiffness.Markov.integral_mirror_mul NonGaussian.Threshold.betaChi_pos Transfer.phase
    (hm (reverse (read h K))) (Stiffness.Markov.stronglyMeasurable_of_dependsOn (Opposite.before K))
    (hm (reverse (read h J))) (Stiffness.Markov.stronglyMeasurable_of_dependsOn (Opposite.before J))
  have hv (X : Observable) : Stiffness.Markov.given Transfer.law (plane 0) (reverse X)
      =ᵐ[vacuum] Stiffness.Markov.given Transfer.law (plane 0) X :=
    Stiffness.Markov.given_mirror NonGaussian.Threshold.betaChi_pos Transfer.phase
      (Wall.integrable X)
  refine Eq.trans ?_ (ht.trans (integral_congr_ae ((hv _).mul (hv _))))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : turn (turn σ) = σ := by
    funext x
    exact congrArg σ ((Stiffness.Markov.mirror 2 0).left_inv x)
  change _ = read h K (turn (turn σ)) * _
  rw [he]

private theorem total (X : Observable) :
    (∫ σ, X σ ∂vacuum) = ∫ σ, predict (square h) X σ ∂vacuum := by
  simpa only [mul_one] using Wall.pull (A := square h) X (H := fun _ => 1)
    measurable_const (fun _ _ _ => rfl) (integrable_const _)

def vector (K : Kernel ↥(square h)) :=
  Stiffness.Markov.given Transfer.law (plane 0) (read h K)

/-- The Gram form is the positive functional at the product
of the adjoint of the second operator and the first. -/
theorem identity (hh : 1 ≤ h) :
    (∫ σ, vector K σ * vector J σ ∂vacuum) =
      ∫ σ, read h ((transpose J).multiply K) σ ∂vacuum := by
  rw [vector,vector,← reverse_sq]
  change (∫ σ, (read h K * reverse (read h J)) σ ∂vacuum) = _
  rw [total (h := h) (read h K * reverse (read h J)),resampled K J hh]
  exact (total _).symm

end Gram
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
