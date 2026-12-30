module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Sphere
public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reflection of the upper half plane in a circle centred on its
negative normal is a disk. Composing the corresponding polar conjugation
with time reversal gives a unitary transport of the physical algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Metric Set
open Planar.Recovery.Plane (space halfSpace future past recordSpace)
open Corner (circle flip flip_eq flip_twice flip_smul Circles)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate region_const)
open UniqueCFT.Geometry.Pulse (above develop_above_plane)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion

theorem circle_twice (w : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    circle w s (circle w s z) = z := by
  rw [circle,circle,add_sub_cancel_left,flip_smul,flip_twice,smul_inv_smul₀
    (sq_pos_of_pos hs).ne',add_sub_cancel]

private theorem across {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ pole r) :
    circle (pole r) (Real.sqrt 2 * r) z ∈ ball 0 r ↔ z ∈ above 0 := by
  have hq : 0 < ‖z - pole r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  have he : ‖circle (pole r) (Real.sqrt 2 * r) z‖ ^ 2 =
      r^2 - 4*r^3*z.im / ‖z - pole r‖ ^ 2 := by
    rw [circle,flip_eq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Complex.sq_norm,
      Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Complex.smul_re,Complex.smul_im,Complex.sub_re,Complex.sub_im]
    have he : ‖z - pole r‖ ^ 2 = z.re^2 + (z.im + r)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      simp only [pole]
      ring
    rw [he] at hq ⊢
    simp only [pole,smul_eq_mul,sub_zero,sub_neg_eq_add]
    field_simp
    ring
  rw [mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _) hr.le,he,sub_lt_self_iff]
  exact (div_pos_iff_of_pos_right hq).trans (mul_pos_iff_of_pos_left (by positivity))

theorem circle_above {r : ℝ} (hr : 0 < r) :
    circle (pole r) (Real.sqrt 2 * r) '' above 0 = ball 0 r := by
  have hp : pole r ∉ above 0 := not_lt.mpr (neg_nonpos.mpr hr.le)
  refine Subset.antisymm (image_subset_iff.mpr fun z hz =>
    (across hr (fun e => hp (e ▸ hz))).mpr hz) ?_
  intro z hz
  have he : circle (pole r) (Real.sqrt 2 * r) z ≠ pole r := by
    intro h
    have h' := circle_twice (pole r) (circle_pos hr) z
    rw [h,circle,sub_self,Corner.flip_zero,smul_zero,add_zero] at h'
    rw [← h',mem_ball_zero_iff] at hz
    have hn : ‖pole r‖ ^ 2 = r ^ 2 := by
      rw [pole,Complex.sq_norm,Complex.normSq_mk]
      ring
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hz |>.ne hn
  exact ⟨_,(across hr he).mp (by rwa [circle_twice _ (circle_pos hr)]),
    circle_twice _ (circle_pos hr) _⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Q : FieldLaw 2} {Δ : ℝ} {j : space Q →ₗᵢ[ℂ] H}
    {hd : Scales Q Δ} {hc : Stress.ConformalLaw Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}

theorem cut_plane (G : Ground H) : G.net.cut 0 = planeNet G.net (above 0) := by
  rw [planeNet_open _ (show IsOpen (above 0) from isOpen_lt continuous_const Complex.continuous_im),develop_above_plane]
  exact congrArg G.net.alg (region_const 0)

/-- A circle is implemented on the net and on its entire magnetic image. -/
def Reflections (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ (w : ℂ) {s : ℝ} (hs : 0 < s), ∃ u : Motion H, u G.vacuum = G.vacuum ∧
    (∀ x, u (j x) = j (lawCircle hd hc hm w hs x)) ∧
    ∀ A : Set ℂ, IsOpen A → w ∉ A →
      conjugate u (planeNet G.net A) = planeNet G.net (circle w s '' A)

theorem Reflections.covers (h : Reflections hd hc hm G j) : Covers hd hc hm G j := by
  intro r hr
  obtain ⟨u,hΩ,hj,hu⟩ := h (pole r) (circle_pos hr)
  refine ⟨u,hΩ,?_,hj⟩
  rw [cut_plane,hu _ (show IsOpen (above 0) from isOpen_lt continuous_const Complex.continuous_im)
    (show pole r ∉ above 0 from not_lt.mpr (neg_nonpos.mpr hr.le)),circle_above hr]

theorem Covers.inverse (h : Covers hd hc hm G j) {r : ℝ} (hr : 0 < r) :
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧
      conjugate u (planeNet G.net (ball 0 r)) = G.net.cut 0 ∧
      ∀ x, u (j x) = j (toDisk hd hc hm hr x) := by
  obtain ⟨u,hΩ,hu,hj⟩ := h hr
  refine ⟨u⁻¹,?_,?_,fun x => ?_⟩
  · exact u.symm_apply_eq.mpr hΩ.symm
  · rw [← hu,UniqueCFT.Geometry.Wedge.conjugate_inv]
  · apply u.symm_apply_eq.mpr
    rw [hj,toDisk,lawCircle_twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
