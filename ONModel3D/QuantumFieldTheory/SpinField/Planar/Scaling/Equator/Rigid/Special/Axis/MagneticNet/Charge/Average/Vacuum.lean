module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average.Vector
public import UniqueCFT.Analysis.Modular.Realization
import UniqueCFT.Analysis.Modular.Exchange

/-! Realize the character-fixed vacuum vector inside the original local algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Set Metric
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Modular (Cyclic eq_of_vacuum realize)
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Subgroup (Motion H)} {χ : D → ℂ} {M : VonNeumannAlgebra H}
    {Ω : H} {A : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem characterHull_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x ξ : H} (hξ : ξ ∈ characterHull D χ x) (L : H →L[ℂ] F) (c : F) (R : ℝ)
    (h : ∀ u : D, ‖L (conj (χ u) • u.val x) - c‖ ≤ R) :
    ‖L ξ - c‖ ≤ R := by
  have hc : Convex ℝ (L ⁻¹' closedBall c R) :=
    (convex_closedBall c R).is_linear_preimage (L.restrictScalars ℝ).toLinearMap.isLinear
  have hs : range (fun u : D => conj (χ u) • u.val x) ⊆ L ⁻¹' closedBall c R := by
    rintro _ ⟨u,rfl⟩
    exact mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (h u))
  have hsub := closure_minimal (convexHull_min hs hc)
    (isClosed_closedBall.preimage L.continuous)
  exact (dist_eq_norm _ _).symm.trans_le (mem_closedBall.mp (hsub hξ))

def twistedOperator (χ : D → ℂ) (u : D) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  conj (χ u) • u.val.conjStarAlgEquiv A

theorem conjugate_mem (hm : ∀ u : D, conjugate u.val M ≤ M) (hA : A ∈ M) (u : D) :
    u.val.conjStarAlgEquiv A ∈ M := by
  apply hm u
  exact mem_conjugate.mpr (by rw [StarAlgEquiv.symm_apply_apply]; exact hA)

theorem twistedOperator_mem (hm : ∀ u : D, conjugate u.val M ≤ M) (hA : A ∈ M) (u : D) :
    twistedOperator χ u A ∈ M :=
  M.toStarSubalgebra.smul_mem (conjugate_mem hm hA u) _

theorem twistedOperator_bound (hχ : ∀ u : D, ‖χ u‖ = 1) (u : D) (x : H) :
    ‖twistedOperator χ u A x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [twistedOperator, smul_apply, norm_smul, Complex.norm_conj,
    hχ, one_mul, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, u.val.norm_map]
  simpa only [u.val.symm.norm_map] using A.le_opNorm (u.val.symm x)

theorem twistedOperator_vacuum (hΩ : ∀ u : D, u.val Ω = Ω) (u : D) :
    twistedOperator χ u A Ω = conj (χ u) • u.val (A Ω) := by
  have he : u.val.symm Ω = Ω := by
    calc
      _ = u.val.symm (u.val Ω) := congrArg u.val.symm (hΩ u).symm
      _ = Ω := u.val.symm_apply_apply Ω
  rw [twistedOperator, smul_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, he]

theorem apply_commutant_vacuum {E B : H →L[ℂ] H} (hE : E ∈ M) (hB : B ∈ M.commutant) :
    B (E Ω) = E (B Ω) := by
  rw [← mul_apply_eq_comp B, ← mul_apply_eq_comp E,
    VonNeumannAlgebra.mem_commutant_iff.mp hB E hE]

theorem character_realize_vacuum (hΩ : ∀ u : D, u.val Ω = Ω) (hc : Cyclic M.commutant Ω)
    (hm : ∀ u : D, conjugate u.val M ≤ M) (hχ : ∀ u : D, ‖χ u‖ = 1)
    (hA : A ∈ M) {ξ : H} (hξ : ξ ∈ characterHull D χ (A Ω)) :
    ∃ E ∈ M, ‖E‖ ≤ ‖A‖ ∧ E Ω = ξ := by
  refine realize hc (norm_nonneg A) fun B hB => ?_
  have he := characterHull_bound hξ B (0 : H) (‖A‖ * ‖B Ω‖) (fun u => by
    rw [sub_zero, ← twistedOperator_vacuum (χ := χ) (A := A) hΩ u,
      apply_commutant_vacuum (twistedOperator_mem hm hA u) hB]
    exact twistedOperator_bound hχ u (B Ω))
  simpa only [sub_zero] using he

theorem character_vacuum_average (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω) (hc : Cyclic M.commutant Ω)
    (hm : ∀ u : D, conjugate u.val M ≤ M) (hχ : ∀ u : D, ‖χ u‖ = 1)
    (hχm : ∀ u v, χ (u * v) = χ u * χ v) (hA : A ∈ M) :
    ∃ E ∈ M, ‖E‖ ≤ ‖A‖ ∧ E Ω ∈ characterHull D χ (A Ω) ∧
      ∀ u : D, u.val.conjStarAlgEquiv E = χ u • E := by
  obtain ⟨ξ,hξ,hfix⟩ := character_vector D hd hcompact χ hχ hχm (A Ω)
  obtain ⟨E,hE,hbound,he⟩ := character_realize_vacuum hΩ hc hm hχ hA hξ
  refine ⟨E,hE,hbound,by rw [he]; exact hξ,fun u => ?_⟩
  refine eq_of_vacuum hc (conjugate_mem hm hE u) (M.toStarSubalgebra.smul_mem hE _) ?_
  have hs : u.val.symm Ω = Ω := by
    calc
      _ = u.val.symm (u.val Ω) := congrArg u.val.symm (hΩ u).symm
      _ = Ω := u.val.symm_apply_apply Ω
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hs, smul_apply, he]
  exact hfix u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
end
