module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Meridian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Realize each elementary spherical motion on a local frame.
The inverse meridian chart is regular throughout the target ball,
as only the antipode of its centre could be lost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Real
open Corner (Rotations)
open Refined.Latitude (center center_inverse)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {f : Frame} {q : ℝ} {z : ℂ}

theorem Turn.near (m : Turn) (f : Frame) {z y : ℂ}
    (he : stereo y = m.act (stereo z)) (w : ℝ) :
    y ∈ (m.frame f).disk w ↔ z ∈ f.disk w := by
  have hi : ⟪(m.frame f).base,stereo y⟫ = ⟪f.base,stereo z⟫ := by
    rw [he]
    exact m.inner ..
  have hc := congrArg (fun x : ℝ => 1-x) hi
  rw [chord (m.frame f).norm_base (stereo_unit _),chord f.norm_base (stereo_unit _)] at hc
  have hh : ‖stereo y-(m.frame f).base‖ = ‖stereo z-f.base‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hc])
  simp only [Frame.disk,mem_ofPred_eq,hh]

theorem Frame.axial (h : Rotations G ξ) (hf : -(3/4:ℝ) ≤ f.base 0) (u : Circle) :
    Nonempty (Frame.Move G ξ f ((Turn.axial u).frame f)) := by
  obtain ⟨U,hu,hx,hi⟩ := axial_action h u
  let r := (rotation u).toHomeomorph
  have he (z : ℂ) := (Turn.axial u).near f (stereo_axial u z) (1/100)
  have hm (z : ℂ) : r z ∈ ((Turn.axial u).frame f).disk (1/100) ↔ z ∈ f.disk (1/100) := he z
  refine ⟨⟨r,r.symm,fun z hz => (hm z).mpr hz,?_,fun z _ => r.symm_apply_apply z,
    fun z _ => r.apply_symm_apply z,?_,?_,?_,fun ho _ => r.isOpenMap _ ho,
    fun ho _ => r.symm.isOpenMap _ ho,U,hu,hx,fun ho ha =>
      hi _ ho ((f.disk_bounded hf le_rfl).subset ha)⟩⟩
  · intro z hz
    exact (hm _).mp (by rw [r.apply_symm_apply]; exact hz)
  · intro z _
    rw [show stereo (r z) = _ from stereo_axial u z]
    exact (Turn.axial u).inner ..
  · intro z _
    rw [show stereo (r z) = _ from stereo_axial u z]
    exact (Turn.axial u).inner ..
  intro z _
  rw [show stereo (r z) = _ from stereo_axial u z]
  exact (Turn.axial u).tangent ..

theorem north_regular (hf : f.base = north) (hq : |q| ≤ 4)
    (hz : z ∈ closure (f.disk (1/100))) : 2-q*z ≠ 0 := by
  have hc : ‖stereo z - f.base‖ ≤ 1/100 := closure_minimal
    (show f.disk (1/100) ⊆ {v | ‖stereo v - f.base‖ ≤ 1/100} from fun z hv => (show ‖stereo z - f.base‖ < 1/100 from hv).le)
    (isClosed_le (stereo_continuous.sub continuous_const).norm continuous_const) hz
  have he := (abs_le.mp ((component (stereo z - f.base) 0).trans hc)).1
  rw [hf] at he
  change -(1/100:ℝ) ≤ stereo z 0 - 1 at he
  rw [stereo_zero] at he
  have hl : 99/100 ≤ (4-‖z‖^2)/(4+‖z‖^2) := by linarith only [he]
  rw [le_div_iff₀ (by positivity)] at hl
  have ht : ‖z‖ < 1/2 := by nlinarith only [hl]
  intro ha
  have h := congrArg norm (sub_eq_zero.mp ha)
  rw [Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,mul_le_mul_of_nonneg_right hq (norm_nonneg z),ht]

theorem reverse_regular (hf : f.base = north)
    (hz : z ∈ ((Turn.tilt q).frame f).disk (1/100)) : 2-(-q:ℝ)*z ≠ 0 := by
  have ht := ((Turn.tilt q).frame f).norm_base
  change ‖(Turn.tilt q).act f.base‖ = 1 at ht
  change ‖stereo z - (Turn.tilt q).act f.base‖ < 1/100 at hz
  rw [hf] at ht hz
  rw [Complex.ofReal_neg,neg_mul,sub_neg_eq_add]
  intro he
  have hu := north_height q z
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
  have hi := (chord_bound ht (stereo_unit z) hz.le).2
  have hn : 0 < 1+⟪(Turn.tilt q).act north,stereo z⟫ := by linarith only [hi]
  exact (mul_pos hn (by positivity)).ne' hu

theorem Frame.tilt (h : Rotations G ξ) (hf : f.base = north) (hq : |q| ≤ 4) :
    Nonempty (Frame.Move G ξ f ((Turn.tilt q).frame f)) := by
  obtain ⟨U,hu,hx,hi⟩ := center_action h q
  have hd (z : ℂ) (hz : z ∈ f.disk (1/100)) := north_regular hf hq (subset_closure hz)
  have hb : -(3/4:ℝ) ≤ f.base 0 := by rw [hf]; change -(3/4:ℝ) ≤ 1; norm_num
  refine ⟨⟨center q,center (-q),fun z hz =>
    ((Turn.tilt q).near f (stereo_center (hd _ hz)) _).mpr hz,?_,
    fun z hz => center_inverse (hd _ hz),?_,?_,?_,?_,
    fun ho hs => center_open ho (fun z hz => hd _ (hs hz)),
    fun ho hs => center_open ho (fun z hz => reverse_regular hf (hs hz)),U,hu,hx,
    fun ho hs => hi _ ho ((f.disk_bounded hb le_rfl).subset hs)
      (fun z hz => north_regular hf hq (closure_mono hs hz))⟩⟩
  · intro z hz
    have h₁ : 2-q*center (-q) z ≠ 0 := by
      simpa only [neg_neg] using Refined.Latitude.inverse_pole (reverse_regular hf hz)
    have h₂ : center q (center (-q) z) = z := by
      simpa only [neg_neg] using center_inverse (reverse_regular hf hz)
    exact ((Turn.tilt q).near f (stereo_center h₁) _).mp (by rw [h₂]; exact hz)
  · intro z hz
    simpa only [neg_neg] using center_inverse (reverse_regular hf hz)
  · intro z hz
    rw [stereo_center (hd _ hz)]
    exact (Turn.tilt q).inner ..
  · intro z hz
    rw [stereo_center (hd _ hz)]
    exact (Turn.tilt q).inner ..
  intro z hz
  rw [stereo_center (hd _ hz)]
  exact (Turn.tilt q).tangent ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
