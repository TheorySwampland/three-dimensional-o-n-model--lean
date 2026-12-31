module

import Mathlib.Analysis.InnerProductSpace.LinearMap

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Periodic

/-! A fixed vector is orthogonal to any limit of a finite difference of a lifted orbit. Thus polynomial dependence along the arithmetic progressions vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


variable {H K W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {q : ℝ} {p : ℕ}

open Network.Flow.Channel (rest coefficient)

local notation "R" => rest t f g D
local notation "B" => t.comp (f.comp D)


namespace Lifted

variable {y : ℕ → K} {z : ℕ → H}
    (h : Lifted t f g D y z) (hc : Channel t f g D e q)
include h hc

theorem orthogonal {x : H} (hx : t x = x) (p : ℕ) :
    Tendsto (fun n => ⟪x,delta p z n⟫_ℝ) atTop (𝓝 0) := by
  have h₁ : Near (fun n => ⟪x,z (n+1)⟫_ℝ) (fun n => ⟪x,z n⟫_ℝ) := by
    have he : (fun n => ⟪x,t (z n)⟫_ℝ) = fun n => ⟪x,z n⟫_ℝ :=
      funext fun n => by rw [← hc.adjoint,hx]
    rw [← he]
    exact h.follows.map (innerSL ℝ x)
  have hd : Near (fun n => ⟪x,z (n+p)⟫_ℝ) (fun n => ⟪x,z n⟫_ℝ) := by
    induction p with
    | zero =>
      unfold Near
      simp only [add_zero,sub_self]
      exact tendsto_const_nhds
    | succ p ih =>
      simp only [← add_assoc]
      exact (h₁.shift p).trans ih
  simp only [delta,inner_sub_right]
  exact hd

variable [CompleteSpace H] (hp : p ≠ 0) (ht : ∀ x, (t^p) x = x → t x = x)
include hp ht

theorem rigid {d : ℕ} (hy : (delta p)^[d] y = 0) :
    ∃ x, t x = x ∧ Tendsto z atTop (𝓝 x) ∧ ∀ n, y n = g x := by
  induction d generalizing y z with
  | zero =>
    change y = 0 at hy
    exact h.periodic hc hp ht fun n => by rw [hy]; rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hy
    obtain ⟨x,hx,hl,hg⟩ := ih (h.shift p) hy
    have he : x = 0 := inner_self_eq_zero.mp
      (tendsto_nhds_unique (((innerSL ℝ x).continuous.tendsto _).comp hl) (h.orthogonal hc hx p))
    apply h.periodic hc hp ht
    intro n
    have h₀ := hg n
    rw [he,map_zero] at h₀
    exact sub_eq_zero.mp h₀

theorem normalized {d : ℕ} (hy : (delta p)^[d] y = 0)
    {P : K →L[ℝ] W} (hP : P.comp (g.comp e) = 1) (hz : P (y 0) = 0) :
    y = 0 := by
  obtain ⟨x,hx,_,hy⟩ := h.rigid hc hp ht hy
  obtain ⟨w,rfl⟩ := hc.exhaust x hx
  have h₀ : w = 0 := by
    rw [hy] at hz
    change (P.comp (g.comp e)) w = 0 at hz
    rw [hP] at hz
    exact hz
  funext n
  rw [hy,h₀,map_zero,map_zero]
  rfl

end Lifted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
