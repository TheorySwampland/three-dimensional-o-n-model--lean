module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Remainder
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith

/-! Spin reversal acts on the two reference points and the two
first responses. Only local intertwining is needed, including at the
terminal scalar pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating the local symmetry transports an odd tangent. -/
theorem odd {g : E →L[ℝ] E} {G : F →L[ℝ] F} {x v : E}
    {T : E → F} {A : E →L[ℝ] F} (hd : HasFDerivAt T A x)
    (he : (G ∘ T) =ᶠ[𝓝 x] (T ∘ g)) (hx : g x = x) (hv : g v = -v) :
    G (A v) = -(A v) := by
  have hd' : HasFDerivAt T A (g x) := by rwa [hx]
  have h1 := G.hasFDerivAt.comp x hd
  have h2 := hd'.comp x g.hasFDerivAt
  have hm : G.comp A = A.comp g := h1.unique (h2.congr_of_eventuallyEq he)
  change G.comp A v = _
  rw [hm, ContinuousLinearMap.comp_apply, hv, map_neg]

namespace State

/-- The background is even and both first responses are odd. -/
structure Parity (s : State E) (g : E →L[ℝ] E) : Prop where
  background : g s.B = s.B
  first : g s.v = -s.v
  source : g s.y = -s.y

variable {s : State E} {g : E →L[ℝ] E} (h : s.Parity g)
include h

theorem Parity.next {T : E → F} {D : E → E →L[ℝ] F} {G : F →L[ℝ] F}
    (hb : HasFDerivAt T (D s.B) s.B) (h0 : HasFDerivAt T (D 0) 0)
    (eb : (G ∘ T) =ᶠ[𝓝 s.B] (T ∘ g)) (e0 : (G ∘ T) =ᶠ[𝓝 0] (T ∘ g)) :
    (s.next T D).Parity G := by
  refine ⟨?_, odd hb eb h.background h.first, odd h0 e0 (map_zero _) h.source⟩
  exact eb.eq_of_nhds.trans (congrArg T h.background)

/-- Cancellation of the two first pressure corrections before
multiplication by the volume. -/
theorem Parity.scalar {P : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hb : HasFDerivAt P (D s.B) s.B) (h0 : HasFDerivAt P (D 0) 0)
    (eb : P =ᶠ[𝓝 s.B] (P ∘ g)) (e0 : P =ᶠ[𝓝 0] (P ∘ g)) :
    (s.next P D).error = P s.X - P s.B - P s.Y := by
  have hv : D s.B s.v = -(D s.B s.v) :=
    odd (G := .id ℝ ℝ) hb eb h.background h.first
  have hy : D 0 s.y = -(D 0 s.y) :=
    odd (G := .id ℝ ℝ) h0 e0 (map_zero _) h.source
  simp only [State.next, error, show D s.B s.v = 0 by linarith, show D 0 s.y = 0 by linarith,
    sub_zero]

theorem Parity.pressure {P : E → ℝ} {D : E → E →L[ℝ] ℝ} {r C L q a : ℝ}
    (k : s.Control r C q a) (hp : Regular P D r C) (ht : P 0 = 0)
    (hl : ‖D s.B‖ ≤ L) (eb : P =ᶠ[𝓝 s.B] (P ∘ g)) (e0 : P =ᶠ[𝓝 0] (P ∘ g))
    (ha : a ≤ 1) (hr : (2*C+1)*q ≤ r) (hq : C*((2*C+1)*q) ≤ 1)
    (hh : ‖s.error‖ ≤ q) :
    |P s.X - P s.B - P s.Y| ≤ (L+1)*‖s.error‖ + cost C*q^2*a := by
  have hb := hp.first _ (k.base.trans (le_add_of_nonneg_right hp.radius))
  have h0 := hp.first 0 (by simpa using add_nonneg hp.radius hp.radius)
  rw [← h.scalar hb h0 eb e0, ← Real.norm_eq_abs]
  exact k.step hp ht hl ha hr hq hh

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
