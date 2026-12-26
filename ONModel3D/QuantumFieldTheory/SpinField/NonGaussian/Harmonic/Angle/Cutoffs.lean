module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Delay

/-! Place the same two cutoffs between the endpoint vectors on each rectangle. Their combined exponential type is twice the common charge exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open Critical.Rotation (leftLabels rightLabels middleLabel positive_of_margin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (AngularPhysicalMargin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularLinkDelay angularLinkDelay_le)
variable [f.NeBot]
open ConstructiveQFT.Model.Ising3D.ScalingLimit (AngularClusterMargin)
open Critical.Rotation (pair pane)
open Long.Profile (gain)
open Insertion (price price_one)
open Real (log exp)
variable {C q b δ : ℝ} {D : AngularOrderedSplit k} {a : Fin (2*k+2) → Tag}
  {h : Limit.Joint ν η f v}

theorem Ends.cutoffs (E : Ends h i j D a w)
    (hη : 0 < η) (hη' : η < 1/8) (hij : i ≠ j) (hγ : 0 < γ)
    (hs : AngularPhysicalMargin D i j (2*w) γ) :
    Strip.Cutoffs (2*gain η)
      (fun θ => (eval ν f v a (planeConfigRotation i j hij θ (D.reconstruct i)) : ℂ)) w := by
  obtain ⟨C,hC,hc⟩ := h.regular
  obtain ⟨A⟩ := Insertion.exists_family h hη hη' i
  let δ := min 1 (γ/2 * exp (-1))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ 1 := min_le_left ..
  let B := price C η δ
  have hp : 0 < B := zero_lt_one.trans_le (price_one hC hη' hd hδ)
  let M := max (E.C^2 * B^2) (3 * (size k B)^2)
  have hM : 0 < M := lt_of_lt_of_le (mul_pos (pow_pos (zero_lt_one.trans_le E.bound) _)
    (pow_pos hp _)) (le_max_left ..)
  have hh : 0 < gain η := lt_trans (by norm_num : (0:ℝ)<3/2) (Long.Profile.gain_gt hη')
  refine ⟨M,2*((k:ℝ)+1)*gain η,log 2/2,16384 * log (exp 1 + k),hM,by positivity,
    half_pos (Real.log_pos (by norm_num)),?_⟩
  intro b hb q hq
  let t := δ*exp (-b)
  obtain ⟨ht,ht',hg,hb'⟩ := delay hd hγ (min_le_right ..) hδ hb
  have hz : 0 ≤ price C η t * q^2 :=
    mul_nonneg (zero_le_one.trans (price_one hC hη' ht ht')) (sq_nonneg _)
  refine ⟨approx E A t (price C η t*q^2),E.regular A hij hγ hs ht hb' _,?_,?_⟩
  · intro z hz'
    refine (E.norm A ht hz _ hz').trans ?_
    have he : E.C^2 * (price C η t * q^2)^2 =
        E.C^2 * B^2 * exp (2 * gain η * b) * q^4 := by
      rw [show price C η t = B * exp (gain η*b) from price_delay C η hd b,
        show 2 * gain η * b = gain η*b + gain η*b by ring,Real.exp_add]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _)) (by positivity)
  intro θ hθ
  refine (error_along E A hc hC hη hη' hij hγ hs ht ht' hg hq hθ).trans ?_
  rw [price_delay C η hd b,size_mul,← mul_assoc,decay,neg_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_nonneg _)) (Real.exp_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
