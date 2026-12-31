module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Align the transported north pole without imposing a fixed
lower bound on its height. The residual action fixes the pole
and acts by a planar rotation with an optional reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Set Metric Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ComplexConjugate RealInnerProductSpace

open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {Q S : Space → Space} {A : Set ℂ} {y : Space}

theorem Preserves.comp (h : Preserves Q) (g : Preserves S) : Preserves (Q ∘ S) :=
  fun x z => (h _ _).trans (g x z)

theorem align (hy : ⟪y,y⟫ = 1) (hh : -1 < y 0) :
    ∃ (u : Circle) (q : ℝ), y = (Turn.axial u).act ((Turn.tilt q).act north) := by
  let z : ℂ := ⟨y 1,y 2⟩
  have hz : (y 0)^2+‖z‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,← add_assoc]
    rw [dot,Matrix.vec3_dotProduct] at hy
    exact hy
  let q := ‖z‖/(1+y 0)
  have hd : 0 < 1 + y 0 := by linarith only [hh]
  have he : (1+q^2)*(1+y 0) = 2 := by
    unfold q
    field_simp
    linarith only [hz]
  have hv : (1-q^2)/(1+q^2) = y 0 := by
    rw [div_eq_iff (by positivity)]
    linarith only [he]
  have hu : 2*q/(1+q^2) = ‖z‖ := by
    rw [div_eq_iff (by positivity),show ‖z‖ = q*(1+y 0) from (div_mul_cancel₀ _ hd.ne').symm]
    linarith only [congrArg (fun t => t*q) he]
  have hm : (Turn.tilt q).act north = triple (y 0) ‖z‖ 0 := by
    simp only [Turn.tilt,Turn.meridian,north,triple_zero,triple_one,triple_two,
      hv,hu,mul_one,mul_zero,sub_zero,add_zero]
  refine ⟨direction z,q,?_⟩
  rw [hm]
  have hr := congrArg Complex.re (norm_mul_direction z)
  have hi := congrArg Complex.im (norm_mul_direction z)
  rw [Complex.re_ofReal_mul] at hr
  rw [Complex.im_ofReal_mul] at hi
  simp only [Turn.axial,Turn.longitude,triple_zero,triple_one,triple_two,mul_zero,sub_zero,add_zero]
  exact space_ext rfl (hr.symm.trans (mul_comm ..)) (hi.symm.trans (mul_comm ..))

def east := triple 0 1 0
def last := triple 0 0 1

theorem east_inner (x : Space) : ⟪east,x⟫ = x 1 := by
  rw [dot,Matrix.vec3_dotProduct,east,triple_zero,triple_one,triple_two]
  ring

theorem last_inner (x : Space) : ⟪last,x⟫ = x 2 := by
  rw [dot,Matrix.vec3_dotProduct,last,triple_zero,triple_one,triple_two]
  ring

theorem handed (h : Preserves Q) (hn : Q north = north) (he : Q east = east) :
    Q = id ∨ Q = reflect := by
  have a (x) := h north x
  have b (x) := h east x
  simp only [hn,north_inner] at a
  simp only [he,east_inner] at b
  have hc := h last last
  rw [last_inner,dot,Matrix.vec3_dotProduct] at hc
  change Q last 0 * Q last 0 + Q last 1 * Q last 1 + Q last 2 * Q last 2 = 1 at hc
  rw [a,b,show last 0 = 0 from rfl,show last 1 = 0 from rfl] at hc
  have hm : Q last 2 ^ 2 = 1^2 := by linarith only [hc]
  have hl (x) : Q last 2 * Q x 2 = x 2 := by
    have hd := h last x
    rw [last_inner,dot,Matrix.vec3_dotProduct] at hd
    change Q last 0 * Q x 0 + Q last 1 * Q x 1 + Q last 2 * Q x 2 = x 2 at hd
    rw [a,b,show last 0 = 0 from rfl,show last 1 = 0 from rfl] at hd
    linarith only [hd]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with hq|hq
  · left
    funext x
    exact space_ext (a x) (b x) (by simpa only [hq,one_mul,id_eq] using hl x)
  right
  funext x
  refine space_ext (a x) (b x) ?_
  change Q x 2 = -x 2
  have hh := hl x
  rw [hq,neg_one_mul] at hh
  exact neg_eq_iff_eq_neg.mp hh

theorem polar (h : Preserves Q) (hn : Q north = north) (ha : Bornology.IsBounded A) :
    Realizes Q A := by
  let f : Frame := ⟨Q north,Q east,1,(h _ _).trans (north_inner _),
    (h _ _).trans (east_inner _),(h _ _).trans (north_inner _),one_pow _⟩
  obtain ⟨u,hu⟩ := Frame.at_north (f := f) hn
  have hh : (Turn.axial u).act east = Q east := congrArg Frame.normal hu
  let S := (Turn.axial u⁻¹).act ∘ Q
  have hs : Preserves S := Preserves.comp (Turn.axial u⁻¹).inner h
  have hv : S north = north := by
    change (Turn.axial u⁻¹).act (Q north) = north
    rw [hn]
    simp only [Turn.axial,Turn.longitude,north,triple_zero,triple_one,
      triple_two,mul_zero,sub_zero,add_zero]
  have he : S east = east := by
    change (Turn.axial u⁻¹).act (Q east) = east
    rw [← hh]
    simpa only [inv_inv] using Turn.unturn u⁻¹ east
  have ho : Q = (Turn.axial u).act ∘ S := funext fun x => (Turn.unturn u (Q x)).symm
  rw [ho]
  rcases handed hs hv he with hl|hl
  · rw [hl]
    exact ⟨_,axial ha u⟩
  rw [hl]
  exact ⟨_,(mirror ha).comp (axial (mirror ha).bounded u)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
end
