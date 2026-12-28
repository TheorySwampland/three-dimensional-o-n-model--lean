module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Euler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.RealTime
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation
import NonzeroQFT.EuclideanTranslationTest
import NonzeroQFT.RegularityMoment

/-!
# From ordered time identities to separated conformal covariance

Translation and orthogonal covariance come from the Euclidean
reconstruction alone. The ordered time equation supplies dilations
one component word at a time.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open FirstZero.Ball (Analytic Similar word_limit)
open ConformalFieldTheory.Ward (RealTime Germ)
open Critical.Rotation (moment_product productTest_apply probes probes_bump)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply
    shiftProbe shiftProbe_apply)
open scoped Topology

variable {μ : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hr : Reconstructs μ B W) (hk : RepresentsSeparated B K)

include hr hk

theorem rigid (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x)
    (hQ : Q.transpose * Q = 1) (b : Point 2) :
    K n l (fun i => Q.mulVec (x i) + b) = K n l x := by
  let y : Config 2 n := fun i => Q.mulVec (x i) + b
  have hy : Function.Injective y := fun _ _ h =>
    hx ((rotationPointEquiv Q hQ).injective (add_right_cancel h))
  let T := fun f => rotationRealTestCLM Q hQ (shiftProbe (-b) f)
  let C := ‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖
  have hrad : Tendsto (fun j => C * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul C
  have hf (j : ℕ) (i : Fin n) :
      IsUnitBumpAt (T (probes y j i)) (x i) (C * Rotation.radius j) := by
    apply NonGaussian.Harmonic.Magnetic.rotated hQ
    simpa only [y, add_neg_cancel_right] using (probes_bump y j i).shift (-b)
  refine tendsto_nhds_unique_of_eventuallyEq
    (word_limit hr.1 hk l hy Rotation.radius_tendsto (probes_bump y))
    (word_limit hr.1 hk l hx hrad hf) (Eventually.of_forall fun j => ?_)
  symm
  apply Complex.ofReal_injective
  unfold FirstZero.Ball.RealWord
  rw [← moment_product hr.1 l (fun i => T (probes y j i)), ← moment_product hr.1 l (probes y j)]
  apply hr.2.1.euclidean _ _ Q b hQ
  intro z
  simp only [productTest_apply, T, rotationRealTestCLM_apply, shiftProbe_apply, sub_neg_eq_add]

variable (ha : Analytic K)
include ha

theorem homogeneous (l : Fin n → Fin 2) (h : Germ Δ (K n l))
    {x : Config 2 n} (hx : Function.Injective x) {r : ℝ} (hr' : 0 < r) :
    K n l (r • x) = r ^ (-(n : ℝ) * Δ) * K n l x := by
  refine Euler.homogeneous (ha n l) ?_ h hx hr'
  intro y hy b
  simpa only [Matrix.one_mulVec] using rigid hr hk l hy (Q := 1) (by simp) b

theorem similar_of_germ (h : ∀ n l, Germ Δ (K n l)) : Similar K Δ := by
  intro n l x hx Q b r hQ hr'
  have hy : Function.Injective (r • x) :=
    fun _ _ h => hx (smul_right_injective _ hr'.ne' h)
  refine Eq.trans ?_ (homogeneous hr hk ha l (h n l) hx hr')
  simpa only [Pi.smul_apply, Matrix.mulVec_smul] using rigid hr hk l hy hQ b

theorem conformal_of_realTime (h : ∀ n l, RealTime Δ (W n l)) : Conformal K Δ := by
  have hg : ∀ n l, Germ Δ (K n l) := fun n l => (h n l).germ hr.2.2.1 hk
  exact ConformalFieldTheory.Ward.conformal ha (similar_of_germ hr hk ha hg) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
