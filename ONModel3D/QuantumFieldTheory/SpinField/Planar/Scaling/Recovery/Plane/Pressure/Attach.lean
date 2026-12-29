module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Restriction

/-! Transfer a boundary marginal bound through any positive exterior factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {k : I → B} {W D : (I → Circle) → ℝ} {F : (B → Circle) → ℝ}
    {S : Finset I} {O : Finset B}

theorem weighted_pin (hk : Function.Injective k)
    (hO : ∀ i, k i ∈ O ↔ i ∈ S) (hW : Continuous W) (hF : Continuous F)
    (he : ∀ z w, (∀ i ∈ O, z i = w i) → F z = F w) :
    (∫ z, F z * pinned S W (z ∘ k) ∂XY.product B) =
      ∫ z, F z * W (z ∘ k) ∂XY.product B := by
  let W' := fun z : B → Circle => W (z ∘ k)
  have hc : Continuous W' := hW.comp (continuous_comp_index k)
  refine Eq.trans ?_ (integral_pinned O hc hF he)
  refine integral_congr_ae (.of_forall fun z => congrArg (F z * ·) ?_)
  have eq (a : B → Circle) : fixAngles O z a ∘ k = fixAngles S (z ∘ k) (a ∘ k) := by
    funext i
    simp only [Function.comp_apply,fixAngles,hO]
  simp only [pinned,eq]
  exact (restrict_integral hk (continuous_curry _ (hW.comp (continuous_fixAngles S)))).symm

theorem weighted_marginal (hk : Function.Injective k)
    (hO : ∀ i, k i ∈ O ↔ i ∈ S) (hW : Continuous W) (hF : Continuous F)
    (he : ∀ z w, (∀ i ∈ O, z i = w i) → F z = F w) :
    (∫ z, F z * marginal S W (z ∘ k) ∂XY.product B) =
      (∫ z, F z * W (z ∘ k) ∂XY.product B) / ∫ z, W z ∂XY.product I := by
  simp only [marginal,← mul_div_assoc,integral_div,weighted_pin hk hO hW hF he]

theorem attach (hk : Function.Injective k)
    (hO : ∀ i, k i ∈ O ↔ i ∈ S) (hW : Continuous W) (hD : Continuous D)
    (hF : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (he : ∀ z w, (∀ i ∈ O, z i = w i) → F z = F w)
    {C : ℝ} (h : ∀ z, marginal S W z ≤ C * marginal S D z) :
    (∫ z, F z * W (z ∘ k) ∂XY.product B) / (∫ z, W z ∂XY.product I) ≤
      C * ((∫ z, F z * D (z ∘ k) ∂XY.product B) / ∫ z, D z ∂XY.product I) := by
  rw [← weighted_marginal hk hO hW hF he,← weighted_marginal hk hO hD hF he,
    ← integral_const_mul]

  have hm {G : (I → Circle) → ℝ} (hg : Continuous G) :
      Continuous (fun z : B → Circle => F z * marginal S G (z ∘ k)) :=
    hF.mul (((continuous_pinned S hg).div_const _).comp (continuous_comp_index k))
  apply integral_mono ((hm hW).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul (hm hD)).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro z
  exact (mul_le_mul_of_nonneg_left (h _) (hp z)).trans_eq (mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
