module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.Linarith

/-! A positivity preserving heat with strictly positive quadratic form cannot erase
a nonzero component of a nonnegative vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

namespace Heats

omit [CompleteSpace H] in
theorem strict_heat (h : Heats J l p) {a : ℝ} (ha : 0 ≤ a) {x : H} (hx : x ≠ 0) :
    0 < (⟪x,p a x⟫_ℂ).re := by
  have hh := div_nonneg ha zero_le_two
  have he := h.add _ _ hh hh x
  rw [add_halves] at he
  have hn : p (a / 2) x ≠ 0 := fun hz => hx (h.heat_injective hh hz)
  rw [he,h.symmetric _ hh]
  exact (pow_pos (norm_pos_iff.mpr hn) 2).trans_eq
    (inner_self_eq_norm_sq (𝕜 := ℂ) (p (a / 2) x)).symm

omit [CompleteSpace H] in
theorem strict_push (h : Heats J l p) {a : ℝ} (ha : 0 ≤ a) {x : H} (hx : x ≠ 0) :
    0 < (⟪x,J.push (p a) x⟫_ℂ).re := by
  have h₁ := h.strict_heat ha (show J.act x ≠ 0 from fun hz => hx (J.act.map_eq_zero_iff.mp hz))
  rw [J.push_apply]
  have he : ⟪x,J.act (p a (J.act x))⟫_ℂ = ⟪p a (J.act x),J.act x⟫_ℂ := by
    simpa only [J.twice] using J.inner_eq (J.act x) (p a (J.act x))
  rw [he,← inner_conj_symm,Complex.conj_re]
  exact h₁

end Heats

namespace Heated

variable (h : Heated M D P C K m) {q T : H →L[ℂ] H}

include h

theorem eq_on_cone {A B : H →L[ℂ] H} (he : ∀ x ∈ P, A x = B x) : A = B := by
  obtain ⟨_,_,⟨W⟩⟩ := h.board
  apply W.E.conjStarAlgEquiv.symm.injective
  refine ext_positive fun f hf => W.E.injective ?_
  change W.E (W.flat A f) = W.E (W.flat B f)
  rw [W.flat_apply,W.flat_apply]
  exact he _ ((W.cone _).mpr hf)

theorem detect (hq : q ∈ D) (hp : IsStarProjection q)
    (hk : ∀ x ∈ P, T x ∈ P) (ht : ∀ x, x ≠ 0 → 0 < (⟪x,T x⟫_ℂ).re)
    {x : H} (hx : x ∈ P) (hz : q (T x) = 0) : q x = 0 := by
  by_contra hne
  have hy := h.projection_keeps hq hp.isIdempotentElem hp.isSelfAdjoint x hx
  have hi : x - q x ∈ P := h.projection_keeps (sub_mem (one_mem D) hq)
    hp.one_sub.isIdempotentElem hp.one_sub.isSelfAdjoint x hx
  have hn := (h.cone_dual (h.real _ hy)).mp hy _ (hk _ hi)
  have hq' : q.adjoint = q := hp.isSelfAdjoint
  have he : ⟪q x,T x⟫_ℂ = 0 := by rw [← q.adjoint_inner_right,hq',hz,inner_zero_right]
  rw [map_sub,inner_sub_right,he,Complex.sub_re,Complex.zero_re] at hn
  linarith [ht _ hne]

theorem commute_of_zero (hq : q ∈ D) (hp : IsStarProjection q) (hc : Commute q K)
    (hz : ∀ e ∈ D, IsStarProjection e → Commute e K →
      ∀ x ∈ P, e x = 0 → e (T x) = 0) : Commute q T := by
  refine h.eq_on_cone fun x hx => ?_
  have hy := h.projection_keeps hq hp.isIdempotentElem hp.isSelfAdjoint x hx
  have hi : x - q x ∈ P := h.projection_keeps (sub_mem (one_mem D) hq)
    hp.one_sub.isIdempotentElem hp.one_sub.isSelfAdjoint x hx
  have he : q (q x) = q x := DFunLike.congr_fun hp.isIdempotentElem.eq _
  have h₁ := hz q hq hp hc _ hi (by rw [map_sub,he,sub_self])
  have h₂ := hz (1-q) (sub_mem (one_mem D) hq) hp.one_sub ((Commute.one_left K).sub_left hc)
    _ hy (by rw [sub_apply,one_apply_eq_self,he,sub_self])
  rw [map_sub,map_sub,sub_eq_zero] at h₁
  rw [sub_apply,one_apply_eq_self,sub_eq_zero] at h₂
  exact h₁.trans h₂.symm

end Heated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
