module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The fixed columns of the update are the readings of the eigenspace, and
its resolvent has a simple pole there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Ring InnerProductSpace Topology

variable {H K W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]

namespace Channel

variable {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K} {e : W →L[ℝ] H} {q : ℝ}

/-- The sum of all coefficients. -/
def sum (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K) : K →L[ℝ] K :=
  g.comp (((1 - rest t f g D)⁻¹ʳ).comp (t.comp (f.comp D)))

/-- The sum of all coefficients, each with its number of steps. -/
def slope (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K) : K →L[ℝ] K :=
  g.comp (((1 - rest t f g D)⁻¹ʳ * (1 - rest t f g D)⁻¹ʳ).comp (t.comp (f.comp D)))

omit [CompleteSpace H] in
theorem split (x : H) : t (f (D (g x))) = t x - rest t f g D x := by
  change _ = t x - t (x - f (D (g x)))
  rw [map_sub,sub_sub_cancel]

variable (h : Channel t f g D e q)
include h

omit [FiniteDimensional ℝ W] in
theorem apply_inverse (x : H) : (1 - rest t f g D)⁻¹ʳ (x - rest t f g D x) = x :=
  congrArg (fun L : H →L[ℝ] H => L x) (Ring.inverse_mul_cancel _ h.unit)

omit [FiniteDimensional ℝ W] in
theorem inverse_apply (x : H) :
    (1 - rest t f g D)⁻¹ʳ x - rest t f g D ((1 - rest t f g D)⁻¹ʳ x) = x :=
  congrArg (fun L : H →L[ℝ] H => L x) (Ring.mul_inverse_cancel _ h.unit)

omit [FiniteDimensional ℝ W] in
/-- The outer readings of the eigenspace solve the update equation. -/
theorem solves : (sum t f g D).comp (g.comp e) = g.comp e := by
  ext w
  have he : t (e w) = e w := congrArg (fun L : W →L[ℝ] H => L w) h.fixed
  change g ((1 - rest t f g D)⁻¹ʳ (t (f (D (g (e w)))))) = g (e w)
  rw [split,he,h.apply_inverse]

/-- Every solution is a reading of the eigenspace. -/
theorem complete {c : W →L[ℝ] K} (hc : (sum t f g D).comp c = c) :
    ∃ s : W →L[ℝ] W, c = (g.comp e).comp s := by
  let x : W →L[ℝ] H := ((1 - rest t f g D)⁻¹ʳ).comp ((t.comp (f.comp D)).comp c)
  have hx (w : W) : g (x w) = c w := congrArg (fun L : W →L[ℝ] K => L w) hc
  have ht (w : W) : t (x w) = x w := by
    have h₁ := h.inverse_apply (t (f (D (c w))))
    change x w - rest t f g D (x w) = t (f (D (c w))) at h₁
    rw [← hx,split] at h₁
    exact (sub_left_inj.mp h₁).symm
  have hr (w : W) : (x : W →ₗ[ℝ] H) w ∈ LinearMap.range (e : W →ₗ[ℝ] H) := by
    obtain ⟨u,hu⟩ := h.exhaust _ (ht w)
    exact ⟨u,hu.symm⟩
  let E := LinearEquiv.ofInjective (e : W →ₗ[ℝ] H) h.injective
  let s : W →ₗ[ℝ] W := E.symm.toLinearMap.comp ((x : W →ₗ[ℝ] H).codRestrict _ hr)
  refine ⟨LinearMap.toContinuousLinearMap s,?_⟩
  ext w
  have hs : e (s w) = x w := congrArg Subtype.val (E.apply_symm_apply ⟨x w,hr w⟩)
  change c w = g (e (s w))
  rw [hs,hx]

omit [FiniteDimensional ℝ W] in
/-- The resolvent has a simple pole, since the step is self-adjoint. -/
theorem simple {c : W →L[ℝ] K} {s : W →L[ℝ] W} {k : ℝ} (hk : k ≠ 0)
    (hc : c - (sum t f g D).comp c = -(k • (slope t f g D).comp ((g.comp e).comp s))) : s = 0 := by
  ext v
  let G := (1 - rest t f g D)⁻¹ʳ
  let u := e (s v)
  have hu : t u = u := congrArg (fun L : W →L[ℝ] H => L (s v)) h.fixed
  let w := G (t (f (D (c v)))) - k • G u
  have h₁ : c v = g w := by
    have h₂ := congrArg (fun L : W →L[ℝ] K => L v) hc
    change c v - g (G (t (f (D (c v))))) = -(k • g (G (G (t (f (D (g u))))))) at h₂
    rw [split,hu,h.apply_inverse,sub_eq_iff_eq_add] at h₂
    rw [h₂,map_sub,map_smul]
    abel
  have h₃ : w - rest t f g D w = t (f (D (c v))) - k • u := by
    have h₄ := h.inverse_apply (t (f (D (c v))))
    have h₅ := h.inverse_apply u
    change G _ - rest t f g D (G _) = _ at h₄
    change G u - rest t f g D (G u) = u at h₅
    change (G _ - k • G u) - rest t f g D (G _ - k • G u) = _
    rw [map_sub,map_smul,sub_sub_sub_comm,h₄,← smul_sub,h₅]
  rw [h₁,split] at h₃
  have h₆ : w = t w - k • u := by
    have := sub_left_inj.mp (h₃.trans (sub_right_comm _ _ _))
    exact this
  have h₇ : ⟪u,w⟫_ℝ = ⟪u,w⟫_ℝ - k * ⟪u,u⟫_ℝ := by
    nth_rw 1 [h₆]
    rw [inner_sub_right,inner_smul_right,← h.adjoint,hu]
  have h₈ : k * ⟪u,u⟫_ℝ = 0 := by linarith only [h₇]
  have h₉ : u = 0 := inner_self_eq_zero.mp ((mul_eq_zero.mp h₈).resolve_left hk)
  exact h.injective (h₉.trans (map_zero e).symm)

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
