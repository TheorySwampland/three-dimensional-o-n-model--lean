module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two pivot sweeps travel in opposite directions. Reflection
in the real line identifies the two orientations at the pole, so
the same price applies after either change of frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Set Matrix
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ComplexConjugate RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {a b : ℝ} {f g : Frame}

theorem conj_chord (z : ℂ) : ‖stereo (conj z) - north‖ = ‖stereo z - north‖ := by
  have hn : ‖north‖ = 1 := (origin 1 (one_pow _)).norm_base
  have h := chord hn (stereo_unit z)
  have h' := chord hn (stereo_unit (conj z))
  rw [north_inner,stereo_zero,Complex.norm_conj] at h'
  rw [north_inner,stereo_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [h,h'])

theorem conj_origin (h : Disk.Rotation.Line G ξ) (ha : a^2 = 1) (hb : b^2 = 1)
    (he : b = -a) : Nonempty (Move G ξ (origin a ha) (origin b hb)) := by
  obtain ⟨u,hu,hv,hi⟩ := h
  refine ⟨⟨conj,conj,fun z hz => ?_,fun z hz => ?_,fun z _ => starRingEnd_self_apply z,
    fun z _ => starRingEnd_self_apply z,?_,?_,?_,?_,?_,u,hu,hv,fun ho _ => hi _ ho⟩⟩
  · exact (conj_chord z).trans_lt (show ‖stereo z - north‖ < 1/100 from hz)
  · exact (conj_chord z).trans_lt (show ‖stereo z - north‖ < 1/100 from hz)
  · intro z _
    change ⟪north,stereo (conj z)⟫ = ⟪north,stereo z⟫
    rw [north_inner,north_inner,stereo_zero,stereo_zero,Complex.norm_conj]
  · intro z _
    simp only [origin,stereo_inner,Complex.norm_conj,Complex.conj_re,Complex.conj_im,
      triple_zero,triple_one,triple_two,zero_mul]
  · intro z _
    rw [tangent,tangent,real_inner_smul_left,real_inner_smul_left,stereo_inner,stereo_inner]
    simp only [origin,skew_zero,skew_one,skew_two,north,triple_zero,triple_one,
      triple_two,Complex.norm_conj,Complex.conj_re,Complex.conj_im,he]
    ring
  · exact fun ho _ => Complex.conjLIE.toHomeomorph.isOpenMap _ ho
  exact fun ho _ => Complex.conjLIE.toHomeomorph.isOpenMap _ ho

theorem change_frame (h : Corner.Rotations G ξ) (hr : Disk.Rotation.Line G ξ)
    (hf : -(3/4:ℝ) ≤ f.base 0) (hg : -(3/4:ℝ) ≤ g.base 0) :
    Nonempty (Move G ξ f g) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (g.hh.trans f.hh.symm) with he|he
  · exact move h hf hg he.symm
  obtain ⟨a⟩ := from_north h hf
  obtain ⟨b⟩ := from_north h hg
  obtain ⟨c⟩ := conj_origin hr f.hh g.hh he
  exact ⟨(a.symm.trans c).trans b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
