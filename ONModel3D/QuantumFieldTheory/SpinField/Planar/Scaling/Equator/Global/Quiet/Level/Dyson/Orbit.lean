module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Evolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Twist
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The cocycle along the imaginary axis acts on words by the
angular integral equation. Both factors of the imaginary unit enter
the derivative, so the perturbation is the negative of the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open Complex MeasureTheory Perturb Set
open UniqueCFT.Modular
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {Y A W : ℂ → H →L[ℂ] H} {V : Unit → ℂ → H →L[ℂ] H} {c : ℝ}

theorem negative_twist (hY : Orbit h h' Y) (hs : ∀ z, star (Y (conj z)) = Y z) :
    ∃ A W, Twist h h' (fun z => -Y z) A W := by
  have hV : Orbit h h' (fun z => -Y z) :=
    ⟨hY.entire.neg,fun _ => neg_mem (hY.mem _),fun t z => by rw [hY.move,map_neg]⟩
  exact exists_twist hV fun z => by rw [star_neg,hs]

private theorem imaginary_deriv (T : Twist h h' (fun z => -Y z) A W) (x : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => A (s*I) x) (A (t*I) (Y (t*I) x)) t := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)*I) I t := by
    have he : HasDerivAt (fun s : ℝ => (s:ℂ)*I) (1*I) t := (ofRealCLM.hasDerivAt (x := t)).mul_const I
    rwa [one_mul] at he
  have hd := (T.deriv (t*I)).clm_apply (hasDerivAt_const ((t:ℂ)*I) x)
  refine (hd.scomp_of_eq t ht rfl).congr_deriv ?_
  rw [map_zero,add_zero,mul_apply_eq_comp,_root_.smul_apply,map_smul,smul_smul,
    I_mul_I,neg_one_smul,show (-Y (t*I)) x = -Y (t*I) x from rfl,map_neg,neg_neg]

def orbitPath (V : Unit → ℂ → H →L[ℂ] H) (A : ℂ → H →L[ℂ] H) (Ω : H) (r : ℝ) (l : Word) : H :=
  A (r*I) (orbitWord V Ω l)

omit [CompleteSpace H] in
theorem orbitPath_cons (V : Unit → ℂ → H →L[ℂ] H) (A : ℂ → H →L[ℂ] H) (Ω : H)
    (t : ℝ) (l : Word) : orbitPath V A Ω t ((t,())::l) =
      A (t*I) (V () (t*I) (orbitWord V Ω l)) := by
  simp only [orbitPath,orbitWord,orbitProduct,List.map_cons,List.prod_cons,zero_add,mul_apply_eq_comp]

theorem orbit_evolution (hΩ : ‖Ω‖ ≤ 1) (hV : ∀ i, Orbit h h' (V i))
    (hb : ∀ i, ‖V i 0‖ ≤ c) (T : Twist h h' (fun z => -V () z) A W) :
    Evolution c (orbitWord V Ω) (orbitPath V A Ω) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hb ())
  have hw (l : Word) (hl : Ordered l) : ‖orbitWord V Ω l‖ ≤ price c l :=
    (orbitWords (c := fun _ => c) hV hb).norm_le hΩ _ _ rfl hl
  have hi : Continuous (fun t : ℝ => (t:ℂ)*I) := continuous_ofReal.mul continuous_const
  have hA : Continuous (fun t : ℝ => A (t*I)) := T.entire.continuous.comp hi
  have hv : Continuous (fun t : ℝ => V () (t*I)) := (hV ()).entire.continuous.comp hi
  have hd (l : Word) : Continuous fun t : ℝ => orbitPath V A Ω t ((t,())::l) := by
    simp_rw [orbitPath_cons]
    exact hA.clm_apply (hv.clm_apply continuous_const)
  refine ⟨hc,hw,fun {r l} _ => (hd l).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self,?_,?_⟩
  · intro r l hr
    have hf (t : ℝ) : HasDerivAt (fun t => orbitPath V A Ω t l)
        (orbitPath V A Ω t ((t,())::l)) t := by
      rw [orbitPath_cons]
      exact imaginary_deriv T _ _
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      ((hd l).intervalIntegrable 0 r)
    have h₀ : orbitPath V A Ω 0 l = orbitWord V Ω l := by
      rw [orbitPath,ofReal_zero,zero_mul,T.zero,one_apply_eq_self]
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.radius.1,he,h₀,
      add_sub_cancel]
  · obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
      hA.continuousOn
    have h₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,Real.pi_pos.le⟩)
    refine ⟨B,h₀,fun {r l} hr => ?_⟩
    exact ((A _).le_of_opNorm_le (hB r hr.radius) _).trans
      (mul_le_mul_of_nonneg_left ((hw l hr.order).trans (price_le_weight hc hr.radius.1 _)) h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson
