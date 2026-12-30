module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Any two frames of the same handedness in the fixed part of the
chart are interchangeable on the physical net. Stopping at the
intermediate frame at the north pole also normalizes a single circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Set Real
open Corner (Rotations)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped RealInnerProductSpace

theorem ext {f g : Frame} (hb : f.base = g.base) (hn : f.normal = g.normal)
    (hh : f.hand = g.hand) : f = g := by
  cases f
  cases g
  congr

def origin (a : ℝ) (ha : a^2 = 1) : Frame where
  base := north
  normal := triple 0 1 0
  hand := a
  bb := north_inner _
  nn := by
    rw [dot,Matrix.vec3_dotProduct,triple_zero,triple_one,triple_two]
    norm_num
  bn := north_inner _
  hh := ha

theorem at_north {f : Frame} (hf : f.base = north) :
    ∃ c : Circle, (Turn.axial c).frame (origin f.hand f.hh) = f := by
  have he := f.bn
  rw [hf,north_inner] at he
  let z : ℂ := ⟨f.normal 1,f.normal 2⟩
  have hz : ‖z‖ = 1 := by
    have h := f.nn
    rw [dot,Matrix.vec3_dotProduct,he,zero_mul,zero_add] at h
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,one_pow]
    exact h
  let c : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨c,ext ?_ ?_ rfl⟩
  · rw [hf]
    simp only [Turn.frame,Turn.axial,Turn.longitude,origin,north,triple_zero,triple_one,
      triple_two,mul_zero,sub_zero,add_zero]
  simp only [Turn.frame,Turn.axial,Turn.longitude,origin,triple_zero,triple_one,triple_two,
    mul_zero,mul_one,sub_zero,add_zero]
  exact space_ext he.symm rfl rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {f g : Frame}

theorem from_north (h : Rotations G ξ) (hf : -(3/4:ℝ) ≤ f.base 0) :
    Nonempty (Move G ξ (origin f.hand f.hh) f) := by
  obtain ⟨u,q,hq,he⟩ := align f.bb hf
  let k := (Turn.axial u⁻¹).frame f
  let j := (Turn.tilt (-q)).frame k
  have hk : k.base = (Turn.tilt q).act north := by
    change (Turn.axial u⁻¹).act f.base = _
    rw [he]
    simpa only [inv_inv] using Turn.unturn u⁻¹ ((Turn.tilt q).act north)
  have hj : j.base = north := by
    change (Turn.tilt (-q)).act k.base = _
    rw [hk]
    simpa only [neg_neg] using Turn.untilt (-q) north
  obtain ⟨c,hc⟩ := at_north hj
  have ha : -(3/4:ℝ) ≤ (origin j.hand j.hh).base 0 := by
    change -(3/4:ℝ) ≤ 1
    norm_num
  have h₁ := axial h ha c
  rw [hc] at h₁
  have h₂ := tilt h hj hq
  have h₂' : (Turn.tilt q).frame j = k := ext (Turn.untilt q _) (Turn.untilt q _) rfl
  rw [h₂'] at h₂
  have h₃ := axial h (show -(3/4:ℝ) ≤ k.base 0 from hf) u
  have h₃' : (Turn.axial u).frame k = f := ext (Turn.unturn u _) (Turn.unturn u _) rfl
  rw [h₃'] at h₃
  exact ⟨(h₁.some.trans h₂.some).trans h₃.some⟩

theorem move (h : Rotations G ξ) (hf : -(3/4:ℝ) ≤ f.base 0) (hg : -(3/4:ℝ) ≤ g.base 0)
    (he : f.hand = g.hand) : Nonempty (Move G ξ f g) := by
  have h₁ := from_north h hf
  have h₂ := from_north h hg
  have hr : origin f.hand f.hh = origin g.hand g.hh := ext rfl rfl he
  rw [hr] at h₁
  exact ⟨h₁.some.symm.trans h₂.some⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
