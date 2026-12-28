module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Limit
import Mathlib.Tactic.Linarith

/-! A fixed four-window approximation supplies every polynomial
variation at its angle. The allowable Gram error is chosen after the
coefficients, with no loss depending on the finite tip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Filter Set
open scoped Real Topology InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : ClosedSubmodule ℝ H} {ξ : H} {N L s c M δ B ε : ℝ} {F P : ℝ → ℝ}

theorem Frame.lower (h : Frame A ξ N L F P s c M δ) (a : Param) (hn : 0 < N)
    (hd : 0 < δ) (hb : ∀ u ∈ Icc (-1 : ℝ) 1, a.edgePrice u ≤ B)
    (he : δ * B ≤ ε) (u : ℝ) :
    ‖a.curve h.X u‖^2 ≤ ‖a.curve h.X 0‖^2 + N *
      (lowerExcess F s c a.b a.p a.v M a.t (base u) + a.drift h.jet * base u + ε * base u^2) := by
  have hr (i) : (a.scalar (base u) i).im = 0 := by
    obtain ⟨_, h'⟩ := a.scalar_real (base u) i
    rw [h', ofReal_im]
  have hh := h.diameter u _ hr
  rw [a.diameter] at hh
  rw [a.center, h.norm, Param.curve, disk_base]
  have hv := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hb _ (base_mem u)) hd.le).trans he) (sq_nonneg (base u))
  refine hh.trans ?_
  have ht := a.evaluated h.jet (base u)
  rw [show N + N * (lowerExcess F s c a.b a.p a.v M a.t (base u) +
    a.drift h.jet * base u + ε * base u^2) =
    N * (1 + lowerExcess F s c a.b a.p a.v M a.t (base u) +
      a.drift h.jet * base u + ε * base u^2) by ring]
  apply mul_le_mul_of_nonneg_left _ hn.le
  linarith only [ht, hv]

theorem Frame.upper (h : Frame A ξ N L F P s c M δ) (a : Param) (hn : 0 < N)
    (hd : 0 < δ) (hc : a.centerPrice ≤ B)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, size (a.scalar (conj (rim r))) ≤ B)
    (he : δ * B + δ * B ≤ ε) (u : ℝ) :
    ‖a.curve h.X (u + π * I)‖^2 ≤ ‖a.curve h.X 0‖^2 + N *
      (upperExcess F P s c a.b a.p a.q a.v M a.t (ratio u) +
        a.drift h.jet * (1 - 2 * ratio u) + ε) := by
  have hr := Ioo_subset_Icc_self (ratio_mem u)
  have hh := h.arc u (a.scalar (conj (rim (ratio u))))
  rw [a.arc] at hh
  rw [a.center, h.norm, Param.curve, disk_upper]
  have h₁ : |1 - 2 * ratio u| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hr.2], by linarith only [hr.1]⟩
  have h₂ : |a.drift h.jet| ≤ δ * B :=
    (a.drift_le h.jet).trans (mul_le_mul_of_nonneg_left hc hd.le)
  have h₃ := (abs_le.mp ((abs_mul _ _).trans_le
    (mul_le_mul h₂ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₂)))).1
  have h₄ := mul_le_mul_of_nonneg_left (hb _ hr) hd.le
  refine hh.trans ?_
  rw [show N + N * (upperExcess F P s c a.b a.p a.q a.v M a.t (ratio u) +
    a.drift h.jet * (1 - 2 * ratio u) + ε) =
    N * (1 + upperExcess F P s c a.b a.p a.q a.v M a.t (ratio u) +
      a.drift h.jet * (1 - 2 * ratio u) + ε) by ring]
  apply mul_le_mul_of_nonneg_left _ hn.le
  linarith only [h₃, h₄, he]

theorem Param.trial (a : Param) (hn : 0 < N) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ L : ℝ, ∀ (A : ClosedSubmodule ℝ H) (ξ : H),
      Frame A ξ N L F P s c M δ →
      Half.Shifted A ξ N L ((a.t * a.v.coeff 1 * P s - a.q.coeff 1) / 4) ε
        (lowerExcess F s c a.b a.p a.v M a.t) (upperExcess F P s c a.b a.p a.q a.v M a.t) := by
  obtain ⟨B, hb, hc, hl, hu⟩ := a.uniform
  let D := max (2 * B) a.slopePrice
  have hD : 0 < D := (mul_pos two_pos hb).trans_le (le_max_left _ _)
  let δ := ε / D
  have hd := div_pos he hD
  have hb' : δ * (2 * B) ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le).trans_eq (div_mul_cancel₀ _ hD.ne')
  have hs : δ * a.slopePrice ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le).trans_eq (div_mul_cancel₀ _ hD.ne')
  refine ⟨δ, hd, fun L A ξ h => ⟨a.drift h.jet, a.curve h.X, a.speed h.X h.V,
    (a.center _).trans h.center, ?_, a.bounded h.bounded, a.mem h.member, a.hasDerivAt h.derivative,
    h.slope a hn hs, h.lower a hn hd hl ?_, h.upper a hn hd hc hu ?_⟩⟩
  · rw [a.center]
    exact h.admits
  · linarith only [hb', he]
  linarith only [hb']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
