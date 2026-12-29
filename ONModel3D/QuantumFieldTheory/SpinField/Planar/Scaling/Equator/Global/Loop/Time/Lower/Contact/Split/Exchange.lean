module

public import UniqueCFT.Entropy.WordAncilla
public import UniqueCFT.Entropy.WordTransport
import UniqueCFT.Conformal.Modular.Tomita

/-! Modular conjugation on two coordinates exchanges the complementary supports. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Set UniqueCFT UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {C : VonNeumannAlgebra E} {u v : E} {P Q : E →L[ℂ] E}

private def column (u v : E) : Space Bool E := put false u + put true v

omit [CompleteSpace E] in
private theorem column_false (u v : E) : column u v false = u := by
  simp [column,put_apply]

omit [CompleteSpace E] in
private theorem column_true (u v : E) : column u v true = v := by
  simp [column,put_apply]

private theorem unit_mem (i j : Bool) :
    (matrixUnit i j : Space Bool E →L[ℂ] Space Bool E) ∈ ampli Bool C :=
  le_join_right _ _ (matrixUnit_mem i j)

private theorem ampli_commutant (C : VonNeumannAlgebra E) :
    (ampli Bool C).commutant = lift Bool C.commutant := by
  refine le_antisymm ?_ (ampli_apart Bool (show Apart C C.commutant from by
    rw [Apart,VonNeumannAlgebra.commutant_commutant])).symm
  intro Z hZ
  have he := diag_of_commuting false fun i j =>
    VonNeumannAlgebra.mem_commutant_iff.mp hZ _ (unit_mem i j)
  refine mem_lift.mpr ⟨entry Z false false,?_,he⟩
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro a ha
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hZ _ (le_join_left _ _ (diag_mem Bool ha))
  have hd := congrArg (fun T => entry T false false) hc
  rwa [left,right] at hd

private theorem put_mem_orbit {M : VonNeumannAlgebra (Space Bool E)}
    {D : VonNeumannAlgebra E} {ξ : Space Bool E} {w x : E} (i : Bool)
    (hx : x ∈ closure (range fun a : D => a.val w))
    (h : ∀ a : D, ∃ b : M, b.val ξ = put i (a.val w)) :
    put i x ∈ (orbitMap M ξ).range.topologicalClosure := by
  refine closure_mono ?_ (image_closure_subset_closure_image (put i).continuous ⟨x,hx,rfl⟩)
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact h a

private theorem ampli_cyclic
    (hadd : ∀ x, P x + Q x = x)
    (hCu : ∀ x, P x ∈ closure (range fun a : C => a.val u))
    (hCv : ∀ x, Q x ∈ closure (range fun a : C => a.val v)) :
    Cyclic (ampli Bool C) (column u v) := by
  let M := ampli Bool C
  let S := (orbitMap M (column u v)).range.topologicalClosure
  have move (i j : Bool) (a : C) : ∃ b : M, b.val (column u v) = put i (a.val (column u v j)) := by
    refine ⟨⟨diag Bool a.val * matrixUnit i j,mul_mem (le_join_left _ _ (diag_mem _ a.property))
      (unit_mem i j)⟩,?_⟩
    change (diag Bool a.val * matrixUnit i j : Space Bool E →L[ℂ] Space Bool E) (column u v) = _
    rw [mul_apply_eq_comp,matrixUnit_apply,diag_put]
  have cover (i : Bool) (x : E) : put i x ∈ S := by
    have hu : put i (P x) ∈ S :=
      put_mem_orbit i (by rw [column_false]; exact hCu x) (move i false)
    have hv : put i (Q x) ∈ S :=
      put_mem_orbit i (by rw [column_true]; exact hCv x) (move i true)
    have h := S.add_mem hu hv
    rwa [← map_add,hadd] at h
  intro z
  change z ∈ S
  rw [decompose z]
  exact Submodule.sum_mem S (fun i _ => cover i (z i))

private theorem ampli_dual_cyclic (hP : P ∈ C.commutant) (hQ : Q ∈ C.commutant)
    (hu : P u = u) (hv : Q v = v) (hPv : P v = 0) (hQu : Q u = 0)
    (hCu : Cyclic C.commutant u) (hCv : Cyclic C.commutant v) :
    Cyclic (ampli Bool C).commutant (column u v) := by
  rw [ampli_commutant]
  let D := lift Bool C.commutant
  let S := (orbitMap D (column u v)).range.topologicalClosure
  have hleft (x : E) : put false x ∈ S := by
    apply put_mem_orbit false (hCu x)
    intro a
    refine ⟨⟨diag Bool (a.val * P),diag_mem Bool (mul_mem a.property hP)⟩,?_⟩
    change diag Bool (a.val * P) (column u v) = _
    rw [column,map_add,diag_put,diag_put,mul_apply_eq_comp,mul_apply_eq_comp,hu,hPv,
      map_zero,map_zero,add_zero]
  have hright (x : E) : put true x ∈ S := by
    apply put_mem_orbit true (hCv x)
    intro a
    refine ⟨⟨diag Bool (a.val * Q),diag_mem Bool (mul_mem a.property hQ)⟩,?_⟩
    change diag Bool (a.val * Q) (column u v) = _
    rw [column,map_add,diag_put,diag_put,mul_apply_eq_comp,mul_apply_eq_comp,hQu,hv,
      map_zero,map_zero,zero_add]
  intro z
  change z ∈ S
  rw [decompose z,Fintype.sum_bool]
  exact S.add_mem (hright (z true)) (hleft (z false))

private theorem star_unit (i j : Bool) :
    star (matrixUnit i j : Space Bool E →L[ℂ] Space Bool E) = matrixUnit j i := by
  apply entry_ext
  intro a b
  rw [entry_star,matrixUnit_entry,matrixUnit_entry]
  by_cases h₁ : a = j <;> by_cases h₂ : b = i <;> simp [h₁,h₂]

omit [CompleteSpace E] in
private theorem unit_mul (i j k : Bool) :
    (matrixUnit i j : Space Bool E →L[ℂ] Space Bool E) * matrixUnit j k = matrixUnit i k := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp,matrixUnit_apply,matrixUnit_apply,put_apply,ite_eq_left rfl,matrixUnit_apply]

private theorem push_commutant {M : VonNeumannAlgebra E} {ξ : E}
    (h : Cyclic M ξ) (h' : Cyclic M.commutant ξ)
    {e : E →L[ℂ] E} (he : e ∈ M) :
    (Modular.modularConjugation (Modular.standard h h')).push e ∈ M.commutant := by
  rw [← Modular.conjugation_image h h']
  exact Conjugation.push_mem_image _ he

private theorem push_eq {M : VonNeumannAlgebra E} {ξ : E}
    (h : Cyclic M ξ) (h' : Cyclic M.commutant ξ)
    {e d : E →L[ℂ] E} (he : e ∈ M) (hd : d ∈ M.commutant)
    (hes : IsSelfAdjoint e) (hds : IsSelfAdjoint d) (hv : e ξ = d ξ) :
    (Modular.modularConjugation (Modular.standard h h')).push e = d := by
  have hfix : (Modular.modularConjugation (Modular.standard h h')).act (e ξ) = e ξ :=
    Modular.polar_vacuum (S := Modular.standard h h') (Modular.selfAdjoint_mem he hes ξ)
      (Modular.commutant_le M ξ (hv ▸ Modular.selfAdjoint_mem hd hds ξ))
  refine h.ext (push_commutant h h' he) hd fun _ _ => ?_
  rw [Conjugation.push_apply,Modular.modularConjugation_vacuum h h',hfix,hv]

/-- The two complementary cyclic supports are equivalent in the commutant. -/
theorem exchange (hP : P ∈ C.commutant) (hQ : Q ∈ C.commutant)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (hsum : P + Q = 1)
    (hu : P u = u) (hv : Q v = v) (hCu : Cyclic C.commutant u) (hCv : Cyclic C.commutant v)
    (hPu : ∀ x, P x ∈ closure (range fun a : C => a.val u))
    (hQv : ∀ x, Q x ∈ closure (range fun a : C => a.val v)) :
    ∃ T ∈ C.commutant, star T * T = P ∧ T * star T = Q := by
  have hadd (x : E) : P x + Q x = x := by
    change (P + Q) x = x
    rw [hsum,one_apply_eq_self]
  have hPv : P v = 0 := by
    have he := hadd v
    rw [hv] at he
    exact add_right_cancel (he.trans (zero_add v).symm)
  have hQu : Q u = 0 := by
    have he := hadd u
    rw [hu] at he
    exact add_left_cancel (he.trans (add_zero u).symm)
  let M := ampli Bool C
  let ξ := column u v
  have h : Cyclic M ξ := ampli_cyclic hadd hPu hQv
  have h' : Cyclic M.commutant ξ := ampli_dual_cyclic hP hQ hu hv hPv hQu hCu hCv
  let J := Modular.modularConjugation (Modular.standard h h')
  have hp₂ : J.push (matrixUnit false false) = diag Bool P := by
    apply push_eq h h' (unit_mem false false)
    · rw [show M = ampli Bool C from rfl,ampli_commutant]
      exact diag_mem Bool hP
    · exact star_unit false false
    · rw [IsSelfAdjoint,← diag_star,hp.isSelfAdjoint.star_eq]
    · change matrixUnit false false (column u v) = diag Bool P (column u v)
      rw [matrixUnit_apply,column_false,column,map_add,diag_put,diag_put,hu,hPv,map_zero,add_zero]
  have hq₂ : J.push (matrixUnit true true) = diag Bool Q := by
    apply push_eq h h' (unit_mem true true)
    · rw [show M = ampli Bool C from rfl,ampli_commutant]
      exact diag_mem Bool hQ
    · exact star_unit true true
    · rw [IsSelfAdjoint,← diag_star,hq.isSelfAdjoint.star_eq]
    · change matrixUnit true true (column u v) = diag Bool Q (column u v)
      rw [matrixUnit_apply,column_true,column,map_add,diag_put,diag_put,hQu,hv,map_zero,zero_add]
  have hJ : J.push (matrixUnit true false) ∈ M.commutant :=
    push_commutant h h' (unit_mem true false)
  rw [show M = ampli Bool C from rfl,ampli_commutant] at hJ
  obtain ⟨T,hT,hdiag⟩ := mem_lift.mp hJ
  refine ⟨T,hT,diag_injective false ?_,diag_injective false ?_⟩
  · rw [diag_mul,diag_star,hdiag,← J.push_star,← J.push_mul,star_unit,unit_mul,hp₂]
  · rw [diag_mul,diag_star,hdiag,← J.push_star,← J.push_mul,star_unit,unit_mul,hq₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
