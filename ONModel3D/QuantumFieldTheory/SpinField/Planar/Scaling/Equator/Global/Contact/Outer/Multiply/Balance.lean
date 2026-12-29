module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Defect
import Mathlib.Tactic.Ring

/-! A self-adjoint insertion is detected by matrix elements against a
cyclic distant algebra. Only its vacuum vector enters these tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Ω : H} {A M : VonNeumannAlgebra H} {T : H →L[ℂ] H} {x y : H}

def Balanced (A M : VonNeumannAlgebra H) (Ω x : H) : Prop :=
  ∀ R ∈ M.commutant, ∀ C ∈ A, ∀ D ∈ A,
    ⟪C Ω,R (D x)⟫_ℂ = ⟪C x,R (D Ω)⟫_ℂ

theorem balanced_zero (A M : VonNeumannAlgebra H) (Ω : H) : Balanced A M Ω 0 := by
  intro R _ C _ D _
  simp

theorem Balanced.add (hx : Balanced A M Ω x) (hy : Balanced A M Ω y) :
    Balanced A M Ω (x+y) := by
  intro R hR C hC D hD
  rw [map_add,map_add,map_add,inner_add_right,inner_add_left,hx R hR C hC D hD,hy R hR C hC D hD]

theorem Balanced.real (hx : Balanced A M Ω x) (r : ℝ) : Balanced A M Ω ((r:ℂ) • x) := by
  intro R hR C hC D hD
  simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,hx R hR C hC D hD]

theorem balanced_closed (A M : VonNeumannAlgebra H) (Ω : H) :
    IsClosed {x | Balanced A M Ω x} := by
  simp only [Balanced,Set.ofPred_forall]
  refine isClosed_iInter fun R => isClosed_iInter fun _ => isClosed_iInter fun C =>
    isClosed_iInter fun _ => isClosed_iInter fun D => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_const.inner (R.continuous.comp D.continuous))
    (C.continuous.inner continuous_const)

private theorem orbit_commute (ht : T ∈ A.commutant) {C : H →L[ℂ] H} (hc : C ∈ A) (x : H) :
    C (T x) = T (C x) :=
  DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp ht C hc) x

theorem balanced_of_mem (ht : T ∈ M) (hc : T ∈ A.commutant) (hs : IsSelfAdjoint T) (Ω : H) :
    Balanced A M Ω (T Ω) := by
  intro R hR C hC D hD
  have hr : R (T (D Ω)) = T (R (D Ω)) := (orbit_commute hR ht _).symm
  have hadj : adjoint T = T := hs
  rw [orbit_commute hc hC,orbit_commute hc hD,hr,← adjoint_inner_left T,hadj]

theorem Balanced.mem (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (hc : T ∈ A.commutant) (hs : IsSelfAdjoint T) (hb : Balanced A M Ω (T Ω)) :
    T ∈ M := by
  rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro R hR
  refine ContinuousLinearMap.ext (congrFun
    ((R * T).continuous.ext_on hcyc (T * R).continuous ?_))
  rintro _ ⟨D,hD,rfl⟩
  apply hcyc.eq_of_inner_right ℂ
  rintro _ ⟨C,hC,rfl⟩
  have hadj : adjoint T = T := hs
  change ⟪C Ω,R (T (D Ω))⟫_ℂ = ⟪C Ω,T (R (D Ω))⟫_ℂ
  rw [← adjoint_inner_left T,hadj,← orbit_commute hc hC,← orbit_commute hc hD]
  exact hb R hR C hC D hD

private theorem orbit_ext {R : H →L[ℂ] H} (hc : T ∈ A.commutant) (hr : R ∈ A.commutant)
    (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω}) (h : T Ω = R Ω) : T = R := by
  refine ContinuousLinearMap.ext (congrFun (T.continuous.ext_on hcyc R.continuous ?_))
  rintro _ ⟨C,hC,rfl⟩
  exact (orbit_commute hc hC _).symm.trans ((congrArg C h).trans (orbit_commute hr hC _))

variable {V : H →ₗᵢ[ℂ] E} {X : E →L[ℂ] E}

theorem pullback_vector (h : X (V Ω) = V x) : pullback V X Ω = x := by
  apply ext_inner_left ℂ
  intro y
  rw [pullback_inner,h,V.inner_map_map]

theorem Reduces.of_vacuum (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (hs : IsSelfAdjoint X) (hc : pullback V X ∈ A.commutant)
    (hc₂ : pullback V (X*X) ∈ A.commutant) (hx : X (V Ω) = V x)
    (hm : pullback V X ∈ M) : Reduces V M X := by
  have hb : star (pullback V X) = pullback V X := by rw [← pullback_star,show star X = X from hs]
  have hmul : pullback V (X * X) = pullback V X * pullback V X := by
    refine orbit_ext hc₂ (A.commutant.mul_mem hc hc) hcyc ?_
    apply ext_inner_left ℂ
    intro y
    rw [mul_apply_eq_comp,pullback_vector hx,pullback_inner,pullback_inner,mul_apply_eq_comp,hx]
  have he (y : H) : ‖X (V y)‖ ^ 2 = ‖pullback V X y‖ ^ 2 := by
    rw [X.apply_norm_sq_eq_inner_adjoint_right,
      (pullback V X).apply_norm_sq_eq_inner_adjoint_right]
    change (⟪V y,(star X * X) (V y)⟫_ℂ).re =
      (⟪y,(star (pullback V X) * pullback V X) y⟫_ℂ).re
    rw [show star X = X from hs,hb,← hmul,pullback_inner]
  have hact (y : H) : X (V y) = V (pullback V X y) := by
    have h : ‖V (pullback V X y) - X (V y)‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ),V.norm_map,← pullback_inner,
        ← norm_sq_eq_re_inner (𝕜 := ℂ),he]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp h))).symm
  exact ⟨hm,hact,fun y => by rw [show star X = X from hs,hb,hact]⟩

theorem Reduces.of_balanced (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (hs : IsSelfAdjoint X) (hc : pullback V X ∈ A.commutant)
    (hc₂ : pullback V (X*X) ∈ A.commutant) (hx : X (V Ω) = V x)
    (hm : Balanced A M Ω x) : Reduces V M X := by
  have hb : IsSelfAdjoint (pullback V X) := by
    change star (pullback V X) = _
    rw [← pullback_star,show star X = X from hs]
  exact Reduces.of_vacuum hcyc hs hc hc₂ hx
    (Balanced.mem hcyc hc hb (by rw [pullback_vector hx]; exact hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
