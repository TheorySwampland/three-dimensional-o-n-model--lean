module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.Zero
import Mathlib.Tactic.Linarith

/-! Mixed vacuum coefficients inherit a geometric bound from the many translated zeros. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Borchers

open Set Filter Metric
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {Ω : H} {P Z : H →L[ℂ] H} {δ u t : ℝ}

def coefficient (D : TubeAxis H) (Ω : H) (X Y : H →L[ℂ] H) (z : ℂ) :=
  inner ℂ (star X Ω) (D.act z (Y Ω))

theorem upper (D : TubeAxis H) (hΩ : ‖Ω‖ = 1) (hP : ‖P‖ ≤ 1) (hZ : ‖Z‖ ≤ 1) :
    UpperBound (coefficient D Ω P Z) 1 where
  hol := (innerSL ℂ (star P Ω)).differentiable.comp_differentiableOn (D.upper _).hol
  cont := (innerSL ℂ (star P Ω)).continuous.comp_continuousOn (D.upper _).cont
  bound z hz := by
    have h₁ := (star P).le_opNorm Ω
    rw [norm_star,hΩ,mul_one] at h₁
    have h₂ := Z.le_opNorm Ω
    rw [hΩ,mul_one] at h₂
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (h₁.trans hP)).trans
        ((D.contract hz _).trans (h₂.trans hZ)))

variable (hv : ∀ t, V t Ω = Ω)

include ha hv in
theorem coefficient_real (P Z : H →L[ℂ] H) (t : ℝ) :
    coefficient D Ω P Z t = inner ℂ Ω ((P*translate V t Z) Ω) := by
  have he : (V t).symm Ω = Ω := (V t).symm_apply_eq.mpr (hv t).symm
  rw [coefficient,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,ha,
    mul_apply_eq_comp,translate,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,he]

include ha hv in
theorem coefficient_flip (hc : Commute P (translate V t Z)) :
    coefficient D Ω P Z t = coefficient D Ω Z P (-(t:ℂ)) := by
  have he : (V t).symm Ω = Ω := (V t).symm_apply_eq.mpr (hv t).symm
  rw [coefficient_real ha hv,hc.eq,mul_apply_eq_comp,translate,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    ← (V t).symm.inner_map_map Ω,LinearIsometryEquiv.symm_apply_apply,he,
    coefficient,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ← Complex.ofReal_neg,ha,V.neg]
  rfl

include ha hv in
theorem coefficient_bound (hδ : 0 < δ) (hΩ : ‖Ω‖ = 1) (hP : ‖P‖ ≤ 1)
    (hZ : ‖Z‖ ≤ 1) (hc : ∀ t : ℝ, |t| < 2*δ → Commute P (translate V t Z))
    (hp : P * Z = 0) (n : ℕ) (hu : 0 < u)
    (hs : ∀ i : ℕ, i < n → |(i:ℝ)*u| ≤ δ/8) (ht : |t| ≤ δ/16) :
    ‖coefficient D Ω P (tower V Z u n) t‖ ≤ (1/2:ℝ)^n := by
  have hn := tower_norm V hZ u n
  obtain ⟨F,hf,hb,he⟩ := edge hδ (upper D hΩ hP hn) (upper D hΩ hn hP)
    (fun _ h => coefficient_flip ha hv (tower_commute hc h n hs))
  let s (i : Fin n) := Complex.ofReal ((i.val:ℝ)*u)
  have hi : Function.Injective s := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ)
      (mul_right_cancel₀ hu.ne' (Complex.ofReal_injective hij)))
  have hsn (i : Fin n) : ‖s i‖ ≤ δ/8 := by
    rw [show s i = Complex.ofReal ((i.val:ℝ)*u) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hs _ i.isLt
  have hz (i : Fin n) : F (s i) = 0 := by
    have hmem : s i ∈ ball (0:ℂ) δ :=
      mem_ball.mpr (by rw [dist_zero_right]; linarith only [hsn i,hδ])
    rw [he _ hmem (by simp [s]),show s i = Complex.ofReal ((i.val:ℝ)*u) from rfl,coefficient_real ha hv,
      tower_zeros hδ hc hp n hs _ i.isLt]
    simp
  have ht' : ‖(t:ℂ)‖ ≤ δ/16 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hm := many_zero hδ hf hb s hi hsn hz ht'
  rwa [he t (mem_ball.mpr (by rw [dist_zero_right]; linarith only [ht',hδ])) (by simp)] at hm

end Borchers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
