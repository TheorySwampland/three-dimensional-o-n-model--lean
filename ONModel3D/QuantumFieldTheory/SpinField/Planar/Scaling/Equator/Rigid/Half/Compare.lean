module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Corner
import UniqueCFT.Conformal.Diamond.Commutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Modular energy from boundary majorants. Only the real trace must
be differentiable at the anchor. The comparison is valid before any
choice of a weight or modular covariance of the trajectory. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter UniqueCFT.Modular Projection.Axis
open UniqueCFT.Diamond (inner_derivative_of_zero)
open scoped Real Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {A : ClosedSubmodule ℝ E} {X : ℂ → E} {V : E} {g : ℂ → ℂ} {L : ℂ}

theorem slope (hf : FiniteForm S.toClosedSubmodule (X 0))
    (hd : HasDerivAt (fun t : ℝ => X t) V 0) :
    HasDerivAt (fun t : ℝ => ⟪X t, motion S t (X 0)⟫_ℂ)
      (⟪V, X 0⟫_ℂ + I * (form S.toClosedSubmodule (X 0) : ℂ)) 0 := by
  have ha : Endpoint S.toClosedSubmodule (X 0) := ⟨⟨S, rfl⟩, hf⟩
  have he := ha.derivative
  simp_rw [evolution_standard] at he
  have hv := inner_derivative_of_zero (hd.sub_const (X 0)) (by simp)
    (motion_continuous S (X 0)).continuousAt
  rw [motion_zero] at hv
  apply (hv.add he).congr_of_eventuallyEq
  filter_upwards with t
  rw [Pi.add_apply, inner_sub_left, sub_add_cancel]

omit [CompleteSpace E] in
private theorem upper (x y : E) :
    (⟪x, y⟫_ℂ).re ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have he := (re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x y)
  nlinarith only [he, sq_nonneg (‖x‖ - ‖y‖)]

/-- A scalar holomorphic majorant of the two boundary square norms
touches the modular comparison at the origin. -/
theorem comparison (he : Endpoint A (X 0)) (h : Bounded X) (hx : ∀ t : ℝ, X t ∈ A)
    (hd : HasDerivAt (fun t : ℝ => X t) V 0) (hg : Bounded g)
    (hg' : HasDerivAt (fun t : ℝ => g t) L 0)
    (ha : (g 0).re = ‖X 0‖ ^ 2)
    (hl : ∀ t : ℝ, ‖X t‖ ^ 2 ≤ (g t).re)
    (hu : ∀ t : ℝ, ‖X (t + π * I)‖ ^ 2 ≤ (g (t + π * I)).re) :
    (⟪X 0, V⟫_ℂ).im + L.im / 2 ≤ form A (X 0) := by
  obtain ⟨S, rfl⟩ := he.standard
  obtain ⟨f, hf, hs, ht⟩ := pairing_limit h hx
  have h₀ : (f 0).re = ‖X 0‖ ^ 2 := by
    have hv : ⟪X 0, X 0⟫_ℂ = ((‖X 0‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    simpa only [ofReal_zero, motion_zero, hv, ofReal_re] using congrArg re (hs 0)
  have hf' : HasDerivAt (fun t : ℝ => f t)
      (⟪V, X 0⟫_ℂ + I * (form S.toClosedSubmodule (X 0) : ℂ)) 0 := by
    simp_rw [hs]
    exact slope he.finite hd
  have hb : Bounded (fun z => (2 : ℂ) * f z) := by
    obtain ⟨B, _, hB⟩ := hf.bound
    refine Bounded.of_bound ((differentiableOn_const _).mul hf.diff)
      (continuousOn_const.mul hf.continuous) (B := 2 * B) fun z hz => ?_
    rw [norm_mul, norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hB z hz) zero_le_two
  have hs' (z : ℂ) : ((2 : ℂ) * f z - g z).re = 2 * (f z).re - (g z).re := by simp
  have hi := (hb.sub hg).inward (L := 2 * (⟪V, X 0⟫_ℂ + I *
    (form S.toClosedSubmodule (X 0) : ℂ)) - L) (by
      intro t
      rw [hs', hs', h₀, ha, hs]
      have hm := upper (X t) (motion S t (X 0))
      rw [(motion S t).norm_map] at hm
      linarith only [hm, hl t]) (by
      intro t
      rw [hs', hs', h₀, ha, ht]
      have hm := upper (motion S t (polar S (X 0))) (X (t + π * I))
      rw [(motion S t).norm_map, (polar S).norm_map] at hm
      linarith only [hm, hu t]) ((hf'.const_mul 2).sub hg')
  rw [← inner_conj_symm] at hi
  simp only [sub_im, mul_im, add_im, conj_im, I_im, I_re, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, zero_mul, one_mul, zero_add, add_zero] at hi
  linarith only [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
