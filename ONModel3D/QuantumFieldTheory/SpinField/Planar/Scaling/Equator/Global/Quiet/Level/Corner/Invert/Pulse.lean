module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Strong
public import UniqueCFT.Entropy.WordConjugation

/-! A lifted pulse of one field under a conjugation. The conjugation is only
known on the powers of the field in the vacuum. The series of the pulse then
shows that the conjugated pulse commutes with all operators that are local
with respect to the support of the image. No series of the image field is
summed inside the algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex
open Projection (field Weak)
open Projection.Entire (System Letter coeff iterate vector state state_cons)
open Rigid.Special.Axis.MagneticNet (compress compress_inner)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular (Cyclic)
open scoped InnerProductSpace ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {P : Set RealTest}

/-- The powers of one real field in the vacuum. -/
def power (A : JointField 2 E (Fin 2)) (i : Fin 2) (f : RealTest) (n : ℕ) : A.domain :=
  (field A i f)^[n] A.vacuum

omit [CompleteSpace E] in
theorem iterate_power (p : Letter P) (n : ℕ) : iterate A p [] n = (power A p.1 p.2.val n).val := by
  suffices h : state A (List.replicate n p ++ []) = power A p.1 p.2.val n from congrArg Subtype.val h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power, Function.iterate_succ_apply', ← power, ← ih, List.replicate_succ, List.cons_append, state_cons]

/-- A bounded operator of the commutant moves from one side of a power to the other. -/
theorem power_pass {K : VonNeumannAlgebra E} {i : Fin 2} {g : RealTest} (h : Weak A K i g)
    {B : E →L[ℂ] E} (hB : B ∈ K.commutant) (n : ℕ) (u : A.domain) :
    ⟪B u.val,((field A i g)^[n] A.vacuum).val⟫_ℂ = ⟪B ((field A i g)^[n] u).val,A.vacuum.val⟫_ℂ := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact (h B hB u _).trans (ih _)

variable (S : System A P) {J J' : E →ₗᵢ[ℂ] H} {C : Conjugation H} {M R : VonNeumannAlgebra H}
    {K : VonNeumannAlgebra E} {B : H →L[ℂ] H} {p : Letter P} {g : RealTest} {t : ℝ}

omit [CompleteSpace H] in
/-- The vector of a conjugated pulse. -/
theorem turned_sum (hv : C.act (J A.vacuum.val) = J A.vacuum.val)
    (hB : ∀ x, B (J x) = J (S.pulse p t x))
    (hg : ∀ n, C.act (J (power A p.1 p.2.val n).val) = J' (power A p.1 g n).val) :
    HasSum (fun n => coeff (-t) n • J' (power A p.1 g n).val) (C.push B (J A.vacuum.val)) := by
  have h₁ := ((S.pulse_sum p [] t).map J J.continuous).map C.act C.act.continuous
  have h₂ : C.push B (J A.vacuum.val) = C.act (J (S.pulse p t (vector A (P := P) []))) := by
    rw [Conjugation.push_apply, hv, hB]
    rfl
  rw [h₂]
  refine h₁.congr_fun fun n => ?_
  change _ = C.act (J (coeff t n • iterate A p [] n))
  rw [iterate_power, map_smul, LinearIsometryEquiv.map_smulₛₗ, hg, System.conj_coeff]

/-- The conjugated pulse commutes with every operator that is spacelike to the
image of the test function. The algebra M provides the dense set of vectors. -/
theorem turned_commute (hc : Cyclic M (J A.vacuum.val)) (hv : C.act (J A.vacuum.val) = J A.vacuum.val)
    (hv' : J' A.vacuum.val = J A.vacuum.val)
    (hB : ∀ x, B (J x) = J (S.pulse p t x)) (hB' : ∀ x, star B (J x) = J (star (S.pulse p t) x))
    (hg : ∀ n, C.act (J (power A p.1 p.2.val n).val) = J' (power A p.1 g n).val)
    (hM : C.push B ∈ M.commutant) (hMR : M ≤ R) (hw : Weak A K p.1 g)
    (hR : ∀ Z ∈ R, compress J' Z ∈ K.commutant) {D : H →L[ℂ] H} (hD : D ∈ R) :
    C.push B * D = D * C.push B := by
  let Ψ := J A.vacuum.val
  let Y := C.push B
  have h₁ : HasSum (fun n => coeff (-t) n • J' (power A p.1 g n).val) (Y Ψ) := turned_sum S hv hB hg
  have h₂ : HasSum (fun n => coeff t n • J' (power A p.1 g n).val) (star Y Ψ) := by
    have h := turned_sum S (t := -t) hv (B := star B) (fun x => by rw [hB', S.pulse_star]) hg
    rwa [neg_neg, C.push_star] at h
  have key (Z : H →L[ℂ] H) (hZ : Z ∈ R) : ⟪star Y Ψ,Z Ψ⟫_ℂ = ⟪star Z Ψ,Y Ψ⟫_ℂ := by
    have h₃ (n : ℕ) : ⟪star Z Ψ,J' (power A p.1 g n).val⟫_ℂ = ⟪J' (power A p.1 g n).val,Z Ψ⟫_ℂ := by
      have h := power_pass hw (hR _ (star_mem hZ)) n A.vacuum
      rw [compress_inner, compress_inner, hv'] at h
      refine h.trans ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rfl
    have h₄ := h₁.mapL (innerSL ℂ (star Z Ψ))
    have h₅ := h₂.mapL (innerSLFlip ℂ (Z Ψ))
    refine (h₅.congr_fun fun n => ?_).unique h₄
    change ⟪star Z Ψ,coeff (-t) n • J' (power A p.1 g n).val⟫_ℂ =
      ⟪coeff t n • J' (power A p.1 g n).val,Z Ψ⟫_ℂ
    rw [inner_smul_right, inner_smul_left, System.conj_coeff, h₃]
  have hY (X : M) : Y (X.val Ψ) = X.val (Y Ψ) :=
    (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hM _ X.property) Ψ).symm
  have hY' (X : M) : star Y (X.val Ψ) = X.val (star Y Ψ) :=
    (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hM) _ X.property) Ψ).symm
  refine DFunLike.coe_injective (DenseRange.equalizer hc (Y * D).continuous (D * Y).continuous (funext fun X => ?_))
  apply ext_inner_left ℂ
  suffices he : (fun y => ⟪y,(Y * D) (X.val Ψ)⟫_ℂ) = fun y => ⟪y,(D * Y) (X.val Ψ)⟫_ℂ from congrFun he
  refine DenseRange.equalizer hc (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    (funext fun X' => ?_)
  have hZ : star X'.val * D * X.val ∈ R := mul_mem (mul_mem (star_mem (hMR X'.property)) hD) (hMR X.property)
  have h := key _ hZ
  change ⟪X'.val Ψ,Y (D (X.val Ψ))⟫_ℂ = ⟪X'.val Ψ,D (Y (X.val Ψ))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hY', hY]
  have h₆ : ⟪X'.val (star Y Ψ),D (X.val Ψ)⟫_ℂ = ⟪star Y Ψ,(star X'.val * D * X.val) Ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    rfl
  have h₇ : ⟪X'.val Ψ,D (X.val (Y Ψ))⟫_ℂ = ⟪star (star X'.val * D * X.val) Ψ,Y Ψ⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint (star X'.val * D * X.val), ContinuousLinearMap.adjoint_inner_left]
    change _ = ⟪Ψ,star X'.val (D (X.val (Y Ψ)))⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [h₆, h₇, h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
