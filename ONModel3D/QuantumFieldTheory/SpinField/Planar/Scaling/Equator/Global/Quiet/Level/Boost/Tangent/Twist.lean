module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Result
public import UniqueCFT.Conformal.Modular.Tomita
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Limit
import all UniqueCFT.Analysis.Modular.Limit.Nested

/-! The vacuum modular derivative of a perturbed vector equals the difference of its two boundary readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent

open Complex Filter Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Perturb
open scoped Topology ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}


local notation "𝕁" => modularConjugation (standard h h')
local notation "q" => (Real.pi * I : ℂ)

theorem closed {S : StandardSubspace H} {x y : ℕ → H} {ξ η : H}
    (hx : Tendsto x atTop (𝓝 ξ)) (hy : Tendsto y atTop (𝓝 η))
    (hd : ∀ n, HasDerivAt (fun t => motion S t (x n)) (y n) 0) :
    HasDerivAt (fun t => motion S t ξ) η 0 :=
  UniqueCFT.Modular.orbit_closed hx hy hd

variable {V A W : ℂ → H →L[ℂ] H}

theorem twist (T : Twist h h' (fun z => -V z) A W) :
    HasDerivAt (fun t => motion (standard h h') t (A q Ω))
      (I • (V 0 (A q Ω) - (𝕁).act (V 0 (A q Ω)))) 0 := by
  have ht : star (-V 0) = -V 0 := by simpa using T.self 0
  have hh := half_push T.orbit
  rw [ht] at hh
  have hm : (𝕁).push (-V 0) ∈ M.commutant := by
    rw [← conjugation_image h h']
    exact Conjugation.push_mem_image _ (T.orbit.mem 0)
  have hc : A q ((-V q) Ω) = -((𝕁).act (V 0 (A q Ω))) := by
    rw [hh,← mul_apply_eq_comp,T.commute hm,mul_apply_eq_comp,
      Conjugation.push_apply,T.conjugate_fixed,_root_.neg_apply,map_neg]
  have ha : HasDerivAt (fun z : ℂ => A (z+q)) (A q * (I • (-V q))) 0 := by
    have he := (T.deriv (0+q)).comp_add_const (0:ℂ) q
    simpa only [zero_add] using he
  have he := ((T.back 0).mul ha).clm_apply (hasDerivAt_const (0:ℂ) Ω)
  have hl : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := ofRealCLM.hasDerivAt
  have hu (t : ℝ) : motion (standard h h') t (A q Ω) = (W t * A (t+q)) Ω := by
    rw [add_comm,T.shift,← mul_assoc,T.left,one_mul,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    have hv : (unitary (standard h h') t).symm Ω = Ω :=
      (unitary _ t).symm_apply_eq.mpr (unitary_vacuum h h' t).symm
    rw [hv]
    rfl
  simp_rw [hu]
  refine (he.scomp_of_eq 0 hl ofReal_zero).congr_deriv ?_
  rw [one_smul,zero_add,T.back_zero,mul_one,one_mul,map_zero,add_zero,
    _root_.add_apply,mul_apply_eq_comp,_root_.neg_apply,
    _root_.smul_apply,_root_.neg_apply,smul_neg,neg_neg,mul_apply_eq_comp,
    _root_.smul_apply,map_smul,hc,smul_neg,smul_sub,sub_eq_add_neg]

theorem bounded {B : H →L[ℂ] H} {V A W : ℕ → ℂ → H →L[ℂ] H} {c : ℝ} {ξ : H}
    (T : ∀ n, Twist h h' (fun z => -V n z) (A n) (W n)) (hb : ∀ n, ‖V n 0‖ ≤ c)
    (hB : ∀ x, Tendsto (fun n => V n 0 x) atTop (𝓝 (B x)))
    (hy : Tendsto (fun n => A n q Ω) atTop (𝓝 ξ)) :
    (𝕁).act ξ = ξ ∧ HasDerivAt (fun t => motion (standard h h') t ξ)
      (I • (B ξ - (𝕁).act (B ξ))) 0 := by
  have h₁ : Tendsto (fun n => V n 0 (A n q Ω)) atTop (𝓝 (B ξ)) :=
    Words.apply_limit (X := fun n (_ : Unit) => V n 0) (c := fun _ => c) (i := ()) hb hy (hB ξ)
  refine ⟨tendsto_nhds_unique (((𝕁).act.continuous.tendsto ξ).comp hy)
    (hy.congr fun n => (T n).conjugate_fixed.symm),?_⟩
  exact closed hy ((h₁.sub (((𝕁).act.continuous.tendsto _).comp h₁)).const_smul I)
    (fun n => twist (T n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent
end
