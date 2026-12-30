module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Linarith

/-! Products of entire modular orbits evaluated at ordered imaginary times.
A common translation is again an entire orbit. At half a period the final
factor acts by a contraction times its original norm in the commutant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Set Perturb
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (conjugate_commutant mem_conjugate)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

/-- Pulling a vector back by the modular group preserves the bound on
all its readings by commutant contractions. -/
theorem modular_back (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (t : ℝ) (v : H) :
    ∃ v', ‖v'‖ ≤ ‖v‖ ∧ sight M.commutant Ω v' ≤ sight M.commutant Ω v ∧
    ∀ x, ⟪v,unitary (standard h h') t x⟫_ℂ = ⟪v',x⟫_ℂ := by
  let U := unitary (standard h h') t
  have hi (x : H) : ⟪v,U x⟫_ℂ = ⟪U.symm v,x⟫_ℂ := by
    rw [← U.inner_map_map (U.symm v) x, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨U.symm v,(U.symm.norm_map _).le,?_,hi⟩
  have : Nonempty {Y : H →L[ℂ] H // Y ∈ M.commutant ∧ ‖Y‖ ≤ 1} := ⟨⟨0,zero_mem _,by simp⟩⟩
  refine ciSup_le fun Y => ?_
  have hY : U.conjStarAlgEquiv Y.val ∈ M.commutant := by
    have he := conjugate_commutant U M
    rw [show _ = M from automorphism h h' t] at he
    refine (congrArg (fun A : VonNeumannAlgebra H => U.conjStarAlgEquiv Y.val ∈ A) he).mpr ?_
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact Y.property.1
  have hb : ‖U.conjStarAlgEquiv Y.val‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.norm_map]
    exact (Y.val.le_of_opNorm_le Y.property.2 _).trans_eq (by rw [U.symm.norm_map])
  have hv := le_sight (v := v) (Ω := Ω) hY hb
  have he : U.symm Ω = Ω := U.symm_apply_eq.mpr (unitary_vacuum h h' t).symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,he,hi,one_mul] at hv
  exact hv

variable {ι : Type*} {Y : ι → ℂ → H →L[ℂ] H} {c : ι → ℝ}

/-- The ordered product with each imaginary argument translated by z. -/
def orbitProduct (Y : ι → ℂ → H →L[ℂ] H) (l : List (ℝ × ι)) (z : ℂ) : H →L[ℂ] H :=
  (l.map fun p => Y p.2 (z + p.1 * I)).prod

/-- The product applied to the vacuum at zero translation. -/
def orbitWord (Y : ι → ℂ → H →L[ℂ] H) (Ω : H) (l : List (ℝ × ι)) : H :=
  orbitProduct Y l 0 Ω

theorem orbitProduct_orbit (hY : ∀ i, Orbit h h' (Y i)) (l : List (ℝ × ι)) :
    Orbit h h' (orbitProduct Y l) := by
  induction l with
  | nil =>
    change Orbit h h' (fun _ => 1)
    simpa only [one_smul] using
      (Orbit.const (h := h) (h' := h') 1)
  | cons p l ih =>
    have hp : Orbit h h' (fun z => Y p.2 (z + p.1 * I)) := by
      refine ⟨(hY p.2).entire.comp (by fun_prop),fun _ => (hY p.2).mem _,fun t z => ?_⟩
      rw [add_right_comm,(hY p.2).move]
    exact hp.mul ih

omit [CompleteSpace H] in
theorem orbitWord_shift (Y : ι → ℂ → H →L[ℂ] H) (Ω : H) (l : List (ℝ × ι)) (τ : ℝ) :
    orbitWord Y Ω (shift τ l) = orbitProduct Y l (τ * I) Ω := by
  simp only [orbitWord,orbitProduct,shift,List.map_map,zero_add]
  congr 2
  exact List.map_congr_left fun p _ => by simp only [Function.comp_apply,ofReal_add,add_mul,add_comm]

omit [CompleteSpace H] in
theorem orbitWord_cons (Y : ι → ℂ → H →L[ℂ] H) (Ω : H) (i : ι) (l : List (ℝ × ι)) :
    orbitWord Y Ω ((0,i) :: l) = Y i 0 (orbitWord Y Ω l) := by
  simp only [orbitWord,orbitProduct,List.map_cons,List.prod_cons,ofReal_zero,zero_mul,zero_add]
  rfl

/-- The word estimates apply with the original operator norm bounds. -/
theorem orbitWords (hY : ∀ i, Orbit h h' (Y i)) (hb : ∀ i, ‖Y i 0‖ ≤ c i) :
    Words (fun t => (unitary (standard h h') t).toLinearIsometry) M.commutant Ω c
      (orbitWord Y Ω) where
  zero x := by rw [unitary_zero]; rfl
  back := modular_back h h'
  nonneg i := (norm_nonneg _).trans (hb i)
  empty := rfl
  lower i l _ := by
    rw [orbitWord_cons]
    exact (Y i 0).le_of_opNorm_le (hb i) _
  upper i l _ := by
    let J := modularConjugation (standard h h')
    let B := J.push (star (Y i 0))
    have hm : B ∈ M.commutant := by
      rw [← conjugation_image h h']
      exact J.push_mem_image (star_mem ((hY i).mem 0))
    refine ⟨B,hm,(J.push_norm_le _).trans ((norm_star _).trans_le (hb i)),?_⟩
    have hc := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hm _
      ((orbitProduct_orbit hY l).mem 0)) Ω
    simp only [orbitWord,orbitProduct,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,zero_add,mul_apply_eq_comp,half_push (hY i)]
    simpa only [orbitProduct,zero_add,mul_apply_eq_comp] using hc
  reach l τ _ _ _ := by
    let P := orbitProduct Y l
    have ho := orbitProduct_orbit hY l
    have hd : Differentiable ℂ (fun z => P z Ω) := ho.entire.clm_apply (differentiable_const Ω)
    have hc : ContinuousOn (fun y : ℝ => ‖P (y * I) Ω‖) (Icc 0 τ) :=
      (hd.continuous.comp (by fun_prop)).norm.continuousOn
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
    refine ⟨fun z => P z Ω,hd.differentiableOn,hd.continuous.continuousOn,
      ⟨C,fun z hz hz' => ?_⟩,ho.real_vacuum,fun t => ?_⟩
    · have hm := ho.move z.re (z.im * I)
      rw [add_comm,re_add_im] at hm
      have he : (unitary (standard h h') z.re).symm Ω = Ω :=
        (unitary (standard h h') z.re).symm_apply_eq.mpr (unitary_vacuum h h' z.re).symm
      change ‖orbitProduct Y l z Ω‖ ≤ _
      rw [hm,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,he,LinearIsometryEquiv.norm_map]
      exact hC ⟨z.im,⟨hz,hz'⟩,rfl⟩
    · change orbitProduct Y l _ Ω = unitary _ _ _
      rw [add_comm,ho.move,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,orbitWord_shift,
        show (unitary (standard h h') t).symm Ω = Ω from
          (unitary (standard h h') t).symm_apply_eq.mpr (unitary_vacuum h h' t).symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
