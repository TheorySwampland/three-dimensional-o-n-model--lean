module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Smooth
import UniqueCFT.Analysis.Modular.Bisognano.Vector
import UniqueCFT.Conformal.Modular.Tomita

/-! The value of an entire cocycle at half a period gives the perturbed
vector. Its relative modular group with respect to the old vector is the
cocycle times the old modular group. The proof exhibits the strip of
analytic vectors that crosses from the algebra to the commutant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Complex Filter Set
open Relative
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology ComplexConjugate

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {V A W : ℂ → E →L[ℂ] E}

private theorem half_push {Y : ℂ → E →L[ℂ] E} (hY : Orbit h h' Y) :
    Y (Real.pi * I) Ω = (modularConjugation (standard h h')).push (star (Y 0)) Ω := by
  have hh := hY.half 0
  rw [ofReal_zero, zero_add, motion_zero] at hh
  rw [hh, Conjugation.push_apply, modularConjugation_vacuum h h']
  rfl

private theorem translate {Y : ℂ → E →L[ℂ] E} (hY : Orbit h h' Y) (t : ℝ) :
    Orbit h h' fun z => Y (z + t) where
  entire := hY.entire.comp (by fun_prop)
  mem z := hY.mem _
  move s z := by rw [add_right_comm, hY.move]

omit [CompleteSpace E] in
private theorem strip_bound {F : ℂ → E →L[ℂ] E} (hF : Continuous F)
    (hb : ∀ z : ℂ, ‖F z‖ ≤ ‖F (z.im * I)‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ∈ Icc 0 Real.pi → ‖F z‖ ≤ C := by
  have hc : ContinuousOn (fun y : ℝ => ‖F (y * I)‖) (Icc 0 Real.pi) :=
    (hF.comp (by fun_prop)).norm.continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨C,(norm_nonneg _).trans (hC ⟨0,⟨le_rfl,Real.pi_pos.le⟩,rfl⟩),
    fun z hz => (hb z).trans (hC ⟨z.im,hz,rfl⟩)⟩

private theorem push_norm (U : E ≃ₗᵢ[ℂ] E) (X : E →L[ℂ] E) : ‖U.conjStarAlgEquiv X‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map]
    exact (X.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

namespace Twist

variable (T : Twist h h' V A W)

include T

/-- The perturbed vector is cyclic and separating. -/
theorem regular : Regular M (A (Real.pi * I) Ω) Ω := by
  let a := A (Real.pi * I)
  let w := W (Real.pi * I)
  refine ⟨fun x => ?_,fun x => ?_,h,h'⟩
  · refine closure_mono ?_ (h x)
    rintro _ ⟨X,rfl⟩
    refine ⟨⟨X.val * w,mul_mem X.property (T.back_mem _)⟩,?_⟩
    change X.val (w (a Ω)) = X.val Ω
    rw [show w (a Ω) = Ω from DFunLike.congr_fun (T.left _) Ω]
  · have hs : Function.Surjective a := fun x => ⟨w x,DFunLike.congr_fun (T.right _) x⟩
    refine closure_mono ?_ (hs.denseRange.comp h' a.continuous x)
    rintro _ ⟨Y,rfl⟩
    exact ⟨Y,DFunLike.congr_fun (T.commute Y.property _).symm Ω⟩

private theorem unitary_le (t : ℝ) : ‖A t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [T.real_norm, one_mul]

private theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ∈ Icc 0 Real.pi → ‖A z‖ ≤ C :=
  strip_bound T.entire.continuous fun z => by
    have hs := T.shift z.re (z.im * I)
    rw [add_comm, re_add_im] at hs
    rw [hs]
    refine (norm_mul_le _ _).trans ((mul_le_mul (T.unitary_le _) (push_norm _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem back_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ∈ Icc 0 Real.pi → ‖W z‖ ≤ C :=
  strip_bound T.back_entire.continuous fun z => by
    have hs := T.back_shift z.re (z.im * I)
    rw [add_comm, re_add_im] at hs
    have hw : ‖W z.re‖ ≤ 1 := by
      rw [← T.star_eq, conj_ofReal, norm_star]
      exact T.unitary_le _
    rw [hs]
    refine (norm_mul_le _ _).trans ((mul_le_mul (push_norm _ _) hw (norm_nonneg _)
      (norm_nonneg _)).trans_eq (mul_one _))

/-- The perturbed relative modular group on the vacuum vector of an orbit. -/
private theorem flow_orbit (S : Slot E K) {X : ℂ → E →L[ℂ] E} (hX : Orbit h h' X) (t : ℝ) :
    S.part T.regular 0 1 t (X 0 Ω) = A t (X t Ω) := by
  let ξ := A (Real.pi * I) Ω
  let J := modularConjugation (standard h h')
  let F (z : ℂ) : K := S.put 0 1 (A z (X z Ω)) + S.put 1 0 (star (X (conj z)) (W z ξ))
  have hX' := hX.adjoint
  have hF : Differentiable ℂ F :=
    ((S.put 0 1).differentiable.comp (T.entire.clm_apply
      (hX.entire.clm_apply (differentiable_const Ω)))).add
    ((S.put 1 0).differentiable.comp (hX'.entire.clm_apply
      (T.back_entire.clm_apply (differentiable_const ξ))))
  have hb : ∃ C : ℝ, ∀ z : ℂ, z.im ∈ Icc 0 Real.pi → ‖F z‖ ≤ C := by
    obtain ⟨a,ha₀,ha⟩ := T.bounded
    obtain ⟨b,hb₀,hb⟩ := T.back_bounded
    obtain ⟨c,hc₀,hc⟩ := hX.bounded
    obtain ⟨d,hd₀,hd⟩ := hX'.bounded
    refine ⟨a*(c*‖Ω‖) + d*(b*‖ξ‖),fun z hz => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · rw [S.put_norm]
      exact (A z).le_of_opNorm_le_of_le (ha z hz) ((X z).le_of_opNorm_le (hc z hz) Ω)
    · rw [S.put_norm]
      exact (star (X (conj z))).le_of_opNorm_le_of_le (hd z hz) ((W z).le_of_opNorm_le (hb z hz) ξ)
  have hcross : Bisognano.Crossing (S.space T.regular) F := by
    refine ⟨hF.differentiableOn,hF.continuous.continuousOn,?_,fun s => ?_,fun s => ?_⟩
    · obtain ⟨C,hC⟩ := hb
      exact ⟨C,fun z hz => hC z ⟨hz.1,hz.2⟩⟩
    · let B := A s * X s
      have hB : B ∈ M := mul_mem (T.mem _) (hX.mem _)
      have hm := selfAdjoint_mem (M := S.rows M) (A := S.left 0 1 B + S.left 1 0 (star B))
        (add_mem (S.left_mem hB 0 1) (S.left_mem (star_mem hB) 1 0)) (by
          rw [IsSelfAdjoint, star_add, S.star_left, S.star_left, star_star, add_comm]) (S.pair ξ Ω)
      rw [add_apply, S.left_pair, S.left_pair] at hm
      have he : star B ξ = star (X (conj (s:ℂ))) (W s ξ) := by
        rw [conj_ofReal, ← T.star_eq, conj_ofReal]
        change star (A s * X s) ξ = _
        rw [star_mul]
        rfl
      simp only [Fin.isValue, one_ne_zero, ite_false, ite_true] at hm
      rw [he] at hm
      exact hm
    · let B := A s * X s
      have hB : B ∈ M := mul_mem (T.mem _) (hX.mem _)
      have hJ : J.push B ∈ M.commutant := by
        rw [← conjugation_image h h']
        exact J.push_mem_image hB
      have h₁ := half_push ((T.orbit_at s).mul (translate hX s))
      have h₂ := half_push ((translate hX' s).mul (T.back_orbit_at s))
      simp only [zero_add, T.back_zero, T.zero, one_mul, mul_one] at h₁ h₂
      have e₁ : A (s + Real.pi * I) (X (s + Real.pi * I) Ω) = star (J.push B) ξ := by
        rw [add_comm (s:ℂ), ← J.push_star]
        have hc := DFunLike.congr_fun (T.commute (star_mem hJ) (Real.pi * I)) Ω
        rw [← J.push_star] at hc
        refine Eq.trans ?_ ((congrArg (A (Real.pi * I)) h₁).trans hc)
        have hr := DFunLike.congr_fun (T.right (Real.pi * I))
          (A (Real.pi * I + s) (X (Real.pi * I + s) Ω))
        exact hr.symm
      have e₂ : star (X (conj (s + Real.pi * I))) (W (s + Real.pi * I) ξ) = J.push B Ω := by
        rw [add_comm (s:ℂ)]
        refine Eq.trans ?_ (h₂.trans ?_)
        · rfl
        · congr 2
          have hb := T.star_back s
          rw [conj_ofReal] at hb
          rw [star_mul, star_star, conj_ofReal, hb]
      have hm := selfAdjoint_mem (M := (S.rows M).commutant)
        (A := S.right 1 0 (star (J.push B)) + S.right 0 1 (J.push B))
        (add_mem (S.right_mem (star_mem hJ) 1 0) (S.right_mem hJ 0 1)) (by
          rw [IsSelfAdjoint, star_add, S.star_right, S.star_right, star_star, add_comm]) (S.pair ξ Ω)
      rw [add_apply, S.right_pair, S.right_pair] at hm
      simp only [Fin.isValue, one_ne_zero, ite_false, ite_true] at hm
      rw [← e₁, ← e₂] at hm
      exact UniqueCFT.Modular.commutant_le _ _ hm
  have he := hcross.evolution t
  change F t = S.flow T.regular t (F 0) at he
  have hp := congrArg (ContinuousLinearMap.adjoint (S.put 0 1)) he
  simp only [F, map_add, S.flow_put, S.take_put] at hp
  simp only [Fin.isValue, and_self, ite_true, zero_ne_one, one_ne_zero, ite_false,
    add_zero, T.zero, one_apply_eq_self] at hp
  exact hp.symm

/-- The perturbed relative modular group is the cocycle times the old
modular group. -/
theorem flow_first (S : Slot E K) (t : ℝ) (x : E) :
    S.part T.regular 0 1 t x = A t (motion (standard h h') t x) := by
  refine (orbit_dense h h').induction (P := fun x =>
    S.part T.regular 0 1 t x = A t (motion (standard h h') t x)) ?_
    (isClosed_eq (S.part T.regular 0 1 t).continuous
      ((A t).continuous.comp (motion (standard h h') t).continuous)) x
  rintro _ ⟨X,hX,rfl⟩
  rw [T.flow_orbit S hX, hX.real_vacuum]

end Twist
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
