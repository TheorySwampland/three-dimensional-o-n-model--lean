module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cubic observation profiles near the affine profile. The strict
curvature inequalities for the profile and its complement persist on
a single neighborhood of coefficients by compactness of the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Set

def cubic (a : Fin 4 → ℝ) (u : ℝ) : ℝ := a 0 + a 1 * u + a 2 * u^2 + a 3 * u^3

def base : Fin 4 → ℝ := ![1/2,1/4,0,0]

theorem cubic_base (u : ℝ) : cubic base u = 1/2 + u/4 := by
  simp [cubic,base]
  ring

def cubicDeriv (a : Fin 4 → ℝ) (u : ℝ) : ℝ := a 1 + 2 * a 2 * u + 3 * a 3 * u^2

def cubicDeriv2 (a : Fin 4 → ℝ) (u : ℝ) : ℝ := 2 * a 2 + 6 * a 3 * u

theorem hasDerivAt_cubic (a : Fin 4 → ℝ) (u : ℝ) :
    HasDerivAt (cubic a) (cubicDeriv a u) u := by
  have hl := ((hasDerivAt_id' u).const_mul (a 1)).const_add (a 0)
  refine ((hl.add ((hasDerivAt_pow 2 u).const_mul (a 2))).add
    ((hasDerivAt_pow 3 u).const_mul (a 3))).congr_deriv ?_
  norm_num [cubicDeriv]
  ring

theorem hasDerivAt_cubicDeriv (a : Fin 4 → ℝ) (u : ℝ) :
    HasDerivAt (cubicDeriv a) (cubicDeriv2 a u) u := by
  have hl := ((hasDerivAt_id' u).const_mul (2 * a 2)).const_add (a 1)
  refine (hl.add ((hasDerivAt_pow 2 u).const_mul (3 * a 3))).congr_deriv ?_
  norm_num [cubicDeriv2]
  ring

private theorem concave_log_interval {F G H : ℝ → ℝ}
    (hF : ∀ u, HasDerivAt F (G u) u) (hG : ∀ u, HasDerivAt G (H u) u)
    (hp : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < F u)
    (hc : ∀ u ∈ Icc (-1 : ℝ) 1, H u * F u < (G u)^2) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun u => Real.log (F u)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := G / F) (f'' := fun u => (H u * F u - G u * G u) / (F u)^2) ?_ ?_ ?_ ?_
  · exact fun u hu => ((hF u).log (hp u hu).ne').continuousAt.continuousWithinAt
  · exact fun u hu => ((hF u).log (hp u (interior_subset hu)).ne').hasDerivWithinAt
  · exact fun u hu => ((hG u).div (hF u) (hp u (interior_subset hu)).ne').hasDerivWithinAt
  · intro u hu
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [sub_nonpos,← sq]
    exact (hc u (interior_subset hu)).le

theorem exists_cubic_profile :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ base ∈ U ∧ ∀ a ∈ U,
      (∀ u ∈ Icc (-1 : ℝ) 1, cubic a u ∈ Ioo (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun u => Real.log (cubic a u)) ∧
      ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun u => Real.log (1 - cubic a u)) := by
  let F (p : (Fin 4 → ℝ) × ℝ) := cubic p.1 p.2
  let G (p : (Fin 4 → ℝ) × ℝ) := cubicDeriv p.1 p.2
  let H (p : (Fin 4 → ℝ) × ℝ) := cubicDeriv2 p.1 p.2
  let W := {p | F p ∈ Ioo (0 : ℝ) 1 ∧ H p * F p < G p ^ 2 ∧
    (-H p) * (1 - F p) < (-G p)^2}
  have hW : IsOpen W := by
    have hf : Continuous F := by unfold F cubic; fun_prop
    have hg : Continuous G := by unfold G cubicDeriv; fun_prop
    have hh : Continuous H := by unfold H cubicDeriv2; fun_prop
    exact (isOpen_Ioo.preimage hf).inter ((isOpen_lt (hh.mul hf) (hg.pow 2)).inter
      (isOpen_lt (hh.neg.mul (continuous_const.sub hf)) (hg.neg.pow 2)))
  have hb : ({base} : Set (Fin 4 → ℝ)) ×ˢ Icc (-1 : ℝ) 1 ⊆ W := by
    rintro ⟨a,u⟩ ⟨ha,hu⟩
    change a = base at ha
    subst a
    have hu' : u ∈ Icc (-1 : ℝ) 1 := hu
    have h₁ : G (base,u) = 1/4 := by simp [G,cubicDeriv,base]
    have h₂ : H (base,u) = 0 := by simp [H,cubicDeriv2,base]
    have h₀ : F (base,u) ∈ Ioo (0 : ℝ) 1 := by
      change cubic base u ∈ Ioo (0 : ℝ) 1
      rw [cubic_base]
      constructor <;> linarith only [hu'.1,hu'.2]
    exact ⟨h₀,by rw [h₁,h₂]; norm_num,by rw [h₁,h₂]; norm_num⟩
  obtain ⟨U,V,hU,_,hbase,hV,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hW hb
  refine ⟨U,hU,hbase rfl,fun a ha => ?_⟩
  have h (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) := hsub (show (a,u) ∈ U ×ˢ V from ⟨ha,hV hu⟩)
  refine ⟨fun u hu => (h u hu).1,?_,?_⟩
  · exact concave_log_interval (hasDerivAt_cubic a) (hasDerivAt_cubicDeriv a)
      (fun u hu => (h u hu).1.1) (fun u hu => (h u hu).2.1)
  · exact concave_log_interval (G := fun u => -cubicDeriv a u) (H := fun u => -cubicDeriv2 a u)
      (fun u => (hasDerivAt_cubic a u).const_sub 1) (fun u => (hasDerivAt_cubicDeriv a u).neg)
      (fun u hu => sub_pos.mpr (h u hu).1.2) (fun u hu => (h u hu).2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
