module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Identity.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test

/-!
# The transport identity for interchanging two fluxes

The Killing equation writes the Jacobian as a skew matrix plus a
scalar matrix. The latter cancels in the commutator with a test
weight. The two remaining terms account for the differentiated
cutoff and the Lie bracket of the velocities.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open QFTInfra.Foundation QFTInfra.CFT Filter
open WardFlux (jac)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {V W : Point 2 → Point 2} {g : Point 2 → ℝ}

private def J (V : Point 2 → Point 2) (x : Point 2) : Tensor := fun a b => jac V x a b

private theorem component (hV : ContDiff ℝ ∞ V) (x u : Point 2) (a : Fin 3) :
    fderiv ℝ V x u a = ∑ c, u c * jac V x a c := by
  refine Eq.trans ?_ (ward_directional (fderiv ℝ (fun p => V p a) x) u).symm
  rw [fderiv_apply (hV.differentiable (by simp) x)]
  rfl

theorem derivative_transport (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (x u : Point 2) :
    fderiv ℝ (transport V g) x u =
      fderiv ℝ (fun p => fderiv ℝ g p u) x (V x) + fderiv ℝ g x (fderiv ℝ V x u) := by
  have dh := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have he : fderiv ℝ (fderiv ℝ g) x u (V x) =
      fderiv ℝ (fderiv ℝ g) x (V x) u :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  unfold transport
  rw [(dh.clm_apply (hV.differentiable (by simp) x).hasFDerivAt).fderiv,
    (dh.clm_apply (hasFDerivAt_const u x)).fderiv]
  simp [he, add_comm]

private theorem transpose_J (hv : Killing V) (x : Point 2) :
    (J V x).transpose = (2 * Killing.rate V x) • (1 : Tensor) - J V x := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have h := Killing.equation hv a b x
  unfold Killing.slot Killing.delta at h
  unfold J
  linarith only [h]

private theorem skew_eq (hv : Killing V) (x : Point 2) :
    skew V x = Killing.rate V x • (1 : Tensor) - (J V x).transpose := by
  ext a b
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.transpose_apply]
  have h := Killing.equation hv a b x
  unfold Killing.slot Killing.delta at h
  unfold skew J
  linarith only [h]

private theorem variation_weight (hV : ContDiff ℝ ∞ V) (hv : Killing V)
    (W : Point 2 → Point 2) (g : Point 2 → ℝ) (x : Point 2) (a b : Fin 3) :
    variation V x (weight W g x) a b =
      fderiv ℝ g x (axis a) * fderiv ℝ V x (W x) b -
        fderiv ℝ g x (fderiv ℝ V x (axis a)) * W x b := by
  have hm (A : Tensor) : variation V x A = A * (J V x).transpose - (J V x).transpose * A := by
    rw [variation, skew_eq hv, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hm, Matrix.sub_apply]
  congr 1
  · rw [Matrix.mul_apply, component hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.transpose_apply]
    exact mul_assoc _ _ _
  · rw [Matrix.mul_apply, ← ward_directional (fderiv ℝ g x) (fderiv ℝ V x (axis a)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.transpose_apply, J, weight, jac, fderiv_apply
      (hV.differentiable (by simp) x), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, axis]
    ring

/-- Pointwise polarization after transferring the spatial derivative off
the passive tensor. No Killing equation is needed for the second field. -/
theorem weight_bracket (hV : ContDiff ℝ ∞ V) (hv : Killing V)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g)
    (x : Point 2) (a b : Fin 3) :
    -fderiv ℝ (fun p => weight W g p a b) x (V x) + variation V x (weight W g x) a b =
      -weight W (transport V g) x a b - weight (VectorField.lieBracket ℝ V W) g x a b := by
  have hs : ContDiff ℝ ∞ (fun p => fderiv ℝ g p (axis a)) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [variation_weight hV hv]
  simp only [weight, derivative_transport hV hg, VectorField.lieBracket, Pi.sub_apply]
  rw [fderiv_fun_mul (hs.differentiable (by simp) x)
    ((contDiff_pi.mp hW b).differentiable (by simp) x), fderiv_apply
      (hW.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  ring

private theorem bracket_entry (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (x : Point 2) (a b : Fin 3) :
    jac (VectorField.lieBracket ℝ V W) x a b =
      transport V (Killing.slot W a b) x - transport W (Killing.slot V a b) x +
        (J W x * J V x - J V x * J W x) a b := by
  have he : (fun p => VectorField.lieBracket ℝ V W p a) =
      (fun p => transport V (fun q => W q a) p - transport W (fun q => V q a) p) := by
    funext p
    simp only [VectorField.lieBracket, Pi.sub_apply, transport,
      fderiv_apply (hW.differentiable (by simp) p), fderiv_apply (hV.differentiable (by simp) p),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hm {F G : Point 2 → Point 2} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
      fderiv ℝ (fun p => F p a) x (fderiv ℝ G x (axis b)) = (J F x * J G x) a b := by
    rw [Matrix.mul_apply, fderiv_apply (hF.differentiable (by simp) x)]
    change fderiv ℝ F x (fderiv ℝ G x (axis b)) a = _
    rw [component hF]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold J jac
    rw [fderiv_apply (hG.differentiable (by simp) x)]
    exact mul_comm _ _
  have hs := contDiff_pi.mp hW a
  have ht := contDiff_pi.mp hV a
  rw [jac, he, fderiv_fun_sub ((transport_smooth hV hs).differentiable (by simp) x)
    ((transport_smooth hW ht).differentiable (by simp) x), sub_apply,
    derivative_transport hV hs, derivative_transport hW ht, hm hW hV, hm hV hW, Matrix.sub_apply]
  unfold transport Killing.slot jac
  ring

private theorem skew_commutator (hv : Killing V) (hw : Killing W) (x : Point 2) :
    (J W x * J V x - J V x * J W x).transpose = -(J W x * J V x - J V x * J W x) := by
  have expand (A B : Tensor) (c d : ℝ) :
      (c • (1 : Tensor) - A) * (d • (1 : Tensor) - B) =
        (c*d) • (1 : Tensor) - c • B - (d • A - A*B) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_J hv, transpose_J hw, expand, expand,
    mul_comm (2 * Killing.rate V x) (2 * Killing.rate W x)]
  abel

private theorem symmetric_transport (V : Point 2 → Point 2)
    (hW : ContDiff ℝ ∞ W) (hw : Killing W) (x : Point 2) (a b : Fin 3) :
    transport V (Killing.slot W a b) x + transport V (Killing.slot W b a) x =
      2 * Killing.delta a b * transport V (Killing.rate W) x := by
  have he := congrArg (fun F : Point 2 → ℝ => fderiv ℝ F x (V x))
    (funext (Killing.equation hw a b))
  rw [fderiv_fun_add ((Killing.smooth_slot hW a b).differentiable (by simp) x)
    ((Killing.smooth_slot hW b a).differentiable (by simp) x),
    (((Killing.smooth_rate hW).differentiable (by simp) x).hasFDerivAt.const_mul
      (2 * Killing.delta a b)).fderiv] at he
  exact he

/-- The symmetric part of the differentiated Lie bracket is the
difference of the transported rates. The matrix commutator is skew. -/
theorem bracket_killing (hV : ContDiff ℝ ∞ V) (hv : Killing V)
    (hW : ContDiff ℝ ∞ W) (hw : Killing W) :
    Killing (VectorField.lieBracket ℝ V W) := by
  intro x
  refine ⟨2 * (transport V (Killing.rate W) x - transport W (Killing.rate V) x), fun a b => ?_⟩
  have hs := symmetric_transport V hW hw x a b
  have ht := symmetric_transport W hV hv x a b
  have he : (J W x * J V x - J V x * J W x) b a =
      -(J W x * J V x - J V x * J W x) a b :=
    congrArg (fun A : Tensor => A a b) (skew_commutator hv hw x)
  rw [bracket_entry hV hW, bracket_entry hV hW]
  unfold Killing.delta at hs ht
  split_ifs at * <;> linarith only [hs,ht,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
