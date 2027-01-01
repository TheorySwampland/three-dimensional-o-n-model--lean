module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Move
public import UniqueCFT.Analysis.Modular.Conjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reflection of the modular strip interchanges an operator and its adjoint at the midpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross


open UniqueCFT.Modular
open Quarter (Pairs test)
open scoped Real ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z a : H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {A : H →L[ℂ] H}

open Complex
open UniqueCFT.Modular.Logarithm (power power_analytic power_real power_top power_le)
open UniqueCFT.Modular.Borchers (strip)

theorem reverse {S : StandardSubspace H} (h : Graph S x y) (h' : Graph S y x) :
    Quarter.along S x (π/2) = polar S (Quarter.along S y (π/2)) := by
  apply ext_inner_left ℂ
  intro a
  let L := innerSL ℂ a
  let M := innerSL ℂ (polar S a)
  let p (z : ℂ) := conj z + π * I
  let F := L ∘ power S x
  let D := M ∘ power S y
  let G (z : ℂ) := conj (D (p z))
  obtain ⟨hd,hc⟩ := power_analytic h
  obtain ⟨hd',hc'⟩ := power_analytic h'
  have hi (z : ℂ) : (p z).im = -z.im+π := by simp [p]
  have hs (z : ℂ) (hz : z ∈ UniqueCFT.Modular.Borchers.strip) : p z ∈ UniqueCFT.Modular.Borchers.strip := by
    change 0 ≤ (p z).im ∧ (p z).im ≤ π
    rw [hi]
    constructor <;> linarith only [hz.1,hz.2]
  have hg : DifferentiableOn ℂ G {z : ℂ | 0 < z.im ∧ z.im < π} := by
    intro z hz
    have he : p z ∈ UniqueCFT.Modular.Borchers.interior := by
      change 0 < (p z).im ∧ (p z).im < π
      rw [hi]
      constructor <;> linarith only [hz.1,hz.2]
    have hu : DifferentiableAt ℂ D (p z) :=
      (M.differentiable _).comp _ (hd'.differentiableAt
        ((isOpen_lt continuous_const continuous_im).inter
          (isOpen_lt continuous_im continuous_const) |>.mem_nhds he))
    have hv : DifferentiableAt ℂ (fun w => D (w + π*I)) (conj z) :=
      hu.comp (f := fun w : ℂ => w + π*I) (conj z) (differentiableAt_id.add_const _)
    have hv' := hv.conj_conj; rw [conj_conj] at hv'; exact hv'.differentiableWithinAt
  have he (t : ℝ) : F t = G t := by
    change ⟪a,power S x t⟫_ℂ = conj ⟪polar S a,power S y (conj (t:ℂ)+π*I)⟫_ℂ
    rw [conj_ofReal,power_real h,power_top h']
    have hj : ⟪polar S a,polar S (motion S t x)⟫_ℂ = ⟪motion S t x,a⟫_ℂ :=
      conjugation_inner S _ _
    rw [hj,inner_conj_symm]
  let b : ℂ := ((π/2:ℝ):ℂ)*I
  have hb : b ∈ UniqueCFT.Modular.Borchers.strip := by
    change 0 ≤ b.im ∧ b.im ≤ π
    simpa only [b,mul_I_im,ofReal_re] using And.intro (half_pos Real.pi_pos).le
      (half_lt_self Real.pi_pos).le
  have he' : F b = G b := by
    refine strip_agree Real.pi_pos (L.differentiable.comp_differentiableOn hd)
      (L.continuous.comp_continuousOn hc) ⟨‖a‖*max ‖x‖ ‖y‖,?_⟩ hg
      (continuous_conj.comp_continuousOn ((M.continuous.comp_continuousOn hc').comp
        (continuous_conj.add continuous_const).continuousOn hs)) ⟨‖polar S a‖*max ‖y‖ ‖x‖,?_⟩ he hb.1 hb.2
    · intro z h₁ h₂
      exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (power_le h ⟨h₁,h₂⟩) (norm_nonneg _))
    intro z h₁ h₂
    unfold G
    rw [norm_conj]
    exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (power_le h' (hs z ⟨h₁,h₂⟩)) (norm_nonneg _))
  have hp : p b = b := by
    unfold p b
    rw [map_mul,conj_ofReal,conj_I,ofReal_div,ofReal_ofNat]
    ring
  change ⟪a,power S x b⟫_ℂ = conj ⟪polar S a,power S y (p b)⟫_ℂ at he'
  have hj : ⟪polar S a,polar S (polar S (power S y b))⟫_ℂ =
      ⟪polar S (power S y b),a⟫_ℂ := conjugation_inner S _ _
  rw [polar_twice] at hj
  rw [hp,hj,inner_conj_symm] at he'
  exact he'

theorem star_test (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (ha : A ∈ B) :
    test u v (star A) (π/2) = polar (standard u v) (test u v A (π/2)) := by
  have hh := local_graph u v (star_mem ha)
  rw [star_star] at hh
  rw [test,star_star]
  exact reverse (local_graph u v ha) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross
end
