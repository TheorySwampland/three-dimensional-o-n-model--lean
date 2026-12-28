module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Vector
import Mathlib.Tactic.Linarith

/-! For the coarse uniform floor, curvature control is needed only
near the center of the diameter. A bound for the two edge norms
takes care of the remaining points. There is just one real window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Set Filter
open scoped Real InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Base (A : ClosedSubmodule ℝ H) (ξ : H) (N L B r : ℝ) where
  X : ℂ → H
  V : H
  slope : ℝ
  center : X 0 = ξ
  norm : ‖X 0‖^2 = N
  admits : Endpoint A (X 0)
  bounded : Half.Bounded X
  member : ∀ u : ℝ, X u ∈ A
  derivative : HasDerivAt (fun u : ℝ => X u) V 0
  lead : L - B * N ≤ (⟪X 0, V⟫_ℂ).im
  linear : |slope| ≤ B
  curvature : ∀ u : ℝ, |base u| ≤ r →
    ‖X u‖^2 ≤ N * (1 + slope * base u + B * base u ^ 2)
  diameter : ∀ u : ℝ, ‖X u‖^2 ≤ N * B
  arc : ∀ u : ℝ, ‖X (u + π * I)‖^2 ≤ N * B

def UniformBase (A : ℝ → ℝ → ClosedSubmodule ℝ H) (ξ : ℝ → H) (E N Y : ℝ) : Prop :=
  ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ᶠ a in atTop, ∀ c ∈ Ioo (0 : ℝ) 1,
    Nonempty (Base (A a (tip Y a c)) (ξ a) N (leading E Y a c) B r)

variable {A : ClosedSubmodule ℝ H} {ξ : H} {N L B r : ℝ}

theorem Base.shifted (h : Base A ξ N L B r) (hn : 0 < N) (hb : 0 < B) (hr : 0 < r) :
    Half.Shifted A ξ N L 0 (2*B + 2*B/r^2) (fun _ => 0) (fun _ => 0) := by
  let C := 2*B + 2*B/r^2
  have hc : 2*B ≤ C := le_add_of_nonneg_right (by positivity)
  have hd : B ≤ C := (by linarith only [hb] : B ≤ 2*B).trans hc
  have hs (x : ℝ) (hx : |x| ≤ 1) : -B ≤ h.slope * x :=
    (abs_le.mp ((abs_mul _ _).trans_le
      ((mul_le_mul h.linear hx (abs_nonneg _) hb.le).trans_eq (mul_one B)))).1
  refine ⟨h.slope, h.X, h.V, h.center, h.admits, h.bounded, h.member, h.derivative, ?_, ?_, ?_⟩
  · linarith only [h.lead, mul_le_mul_of_nonneg_left hd hn.le]
  · intro u
    simp only [h.norm, zero_add]
    by_cases hu : |base u| ≤ r
    · exact (h.curvature u hu).trans (by
        rw [mul_add, mul_add N 1, mul_one]
        linarith only [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hd (sq_nonneg (base u))) hn.le])
    have hx : r^2 ≤ base u^2 := sq_le_sq.mpr ((abs_of_pos hr).trans_le (not_le.mp hu).le)
    have he : 2*B ≤ C * base u^2 := by
      have ht : 2*B/r^2 ≤ C := le_add_of_nonneg_left (by positivity)
      exact ((div_le_iff₀ (sq_pos_of_pos hr)).mp ht).trans
        (mul_le_mul_of_nonneg_left hx (hb.le.trans hd))
    have hf : B ≤ 1 + (h.slope * base u + C * base u^2) := by
      linarith only [he, hs _ (abs_le.mpr (base_mem u))]
    exact (h.diameter u).trans ((mul_le_mul_of_nonneg_left hf hn.le).trans_eq (by ring))
  intro u
  simp only [h.norm, zero_add]
  have ht := ratio_mem u
  have hx : |1 - 2 * ratio u| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hf : B ≤ 1 + (h.slope * (1 - 2 * ratio u) + C) := by
    linarith only [hc, hs _ hx]
  exact (h.arc u).trans ((mul_le_mul_of_nonneg_left hf hn.le).trans_eq (by ring))

theorem UniformBase.common {A : ℝ → ℝ → ClosedSubmodule ℝ H} {ξ : ℝ → H} {E Y : ℝ}
    (h : UniformBase A ξ E N Y) (hn : 0 < N) : Common A ξ E N Y := by
  obtain ⟨B, r, hb, hr, h⟩ := h
  exact ⟨2*B + 2*B/r^2, h.mono fun _ ha c hc =>
    (ha c hc).elim fun h => h.shifted hn hb hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
