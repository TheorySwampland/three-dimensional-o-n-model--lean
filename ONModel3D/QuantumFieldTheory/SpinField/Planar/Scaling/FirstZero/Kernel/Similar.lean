module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Fluctuation

/-! A rigid motion preserves each labelled real moment. Pulling an
individual probability window through a dilation adds its volume
factor, leaving exactly one field weight per insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointDistribution)
open Critical.Rotation (moment_product productTest_apply probes probes_bump)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply
    shiftProbe shiftProbe_apply)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}

private theorem rigid_word (hr : Reconstructs μ M W) (hQ : Q.transpose * Q = 1)
    (b : Point 2) (T : RealTest → RealTest) (hT : ∀ f x, T f x = f (Q.mulVec x + b))
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    RealWord μ l (T ∘ f) = RealWord μ l f := by
  apply Complex.ofReal_injective
  unfold RealWord
  rw [← moment_product hr.1 l (T ∘ f), ← moment_product hr.1 l f]
  apply hr.2.1.euclidean _ _ Q b hQ
  intro x
  simp only [productTest_apply,Function.comp_apply,hT]

private theorem density_word (hs : Scales μ Δ) (r : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    RealWord μ l (Radial.density r ∘ f) = (r.val ^ Δ) ^ n * RealWord μ l f := by
  have hT : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  have hm : μ.map (fun ω => ω.comp (Dilation.pull r)) =
      μ.map (fun ω => r.val ^ (Δ - 3) • ω) := hs r
  have htest (i : Fin 2) (u : RealTest) :
      componentTest (N := 2) i (Radial.density r u) =
        r.val ^ 3 • Dilation.pull r (componentTest (N := 2) i u) :=
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))).map_smul
      (r.val ^ 3) (Dilation.probe r u)
  have he : RealWord μ l (Radial.density r ∘ f) =
      (r.val ^ 3) ^ n * RealWord (μ.map (fun ω => ω.comp (Dilation.pull r))) l f := by
    unfold RealWord mixedMoment
    rw [ProbabilityMeasure.toMeasure_map, integral_map hT.measurable.aemeasurable
      (OrderedPhase.continuous_product _).aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, htest, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      Finset.prod_mul_distrib, Fin.prod_const]
  have hx : r.val ^ 3 * r.val ^ (Δ - 3) = r.val ^ Δ := by
    rw [← Real.rpow_natCast r.val 3, ← Real.rpow_add r.property]
    norm_num
  rw [he, hm, RealWord, mixedMoment_map_smul, ← mul_assoc, ← mul_pow, hx]
  rfl

theorem similar (hr : Reconstructs μ M W) (hk : RepresentsSeparated M K) (hs : Scales μ Δ) :
    Similar K Δ := by
  intro n l x hx Q b r hQ hR
  let y : Config 2 n := fun i => r • Q.mulVec (x i) + b
  have hy : Function.Injective y := by
    intro i j he
    exact hx ((rotationPointEquiv Q hQ).injective
      (smul_right_injective (Point 2) hR.ne' (add_right_cancel he)))
  let s : Spacing := ⟨r,hR⟩
  let C := ‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖
  let P (j : ℕ) := shiftProbe (-b) ∘ probes y j
  let F (j : ℕ) := rotationRealTestCLM Q hQ ∘ Radial.density s ∘ P j
  have hrad : Tendsto (fun j => C * (r⁻¹ * Rotation.radius j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Rotation.radius_tendsto.const_mul r⁻¹).const_mul C
  have hf (j : ℕ) (i : Fin n) :
      IsUnitBumpAt (F j i) (x i) (C * (r⁻¹ * Rotation.radius j)) := by
    have hp : IsUnitBumpAt (P j i) (r • Q.mulVec (x i)) (Rotation.radius j) := by
      simpa only [P,Function.comp_apply,y,add_neg_cancel_right] using
        (probes_bump y j i).shift (-b)
    exact NonGaussian.Harmonic.Magnetic.rotated hQ (Radial.density_bump s hp)
  have he : K n l x = (r ^ Δ) ^ n * K n l y := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (word_limit hr.1 hk l hx hrad hf)
      ((word_limit hr.1 hk l hy Rotation.radius_tendsto (probes_bump y)).const_mul _)
      (Eventually.of_forall fun j => ?_)
    have hshift : RealWord μ l (P j) = RealWord μ l (probes y j) :=
      rigid_word hr (Q := 1) (by simp) b (shiftProbe (-b))
        (fun f x => by rw [shiftProbe_apply,sub_neg_eq_add,Matrix.one_mulVec]) l _
    refine (rigid_word hr hQ 0 (rotationRealTestCLM Q hQ)
      (fun f x => by rw [rotationRealTestCLM_apply,add_zero]) l
      (Radial.density s ∘ P j)).trans ?_
    rw [density_word hs, hshift]
  change K n l y = _
  rw [he, neg_mul, mul_comm (n : ℝ) Δ, Real.rpow_neg hR.le,
    Real.rpow_mul_natCast hR.le, ← mul_assoc, inv_mul_cancel₀
      (pow_ne_zero _ (Real.rpow_pos_of_pos hR Δ).ne'), one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
