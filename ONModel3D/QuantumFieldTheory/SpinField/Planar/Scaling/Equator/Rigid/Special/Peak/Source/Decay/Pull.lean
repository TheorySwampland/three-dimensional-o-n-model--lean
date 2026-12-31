module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Pull.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! In stereographic coordinates the normalized inverse length is a quadratic polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem)
open scoped Topology

variable {g : Point 2 → Point 2} {k : Point 2 → ℝ} {x : Point 2}
    {C r : ℝ} {R : Point 2 → ℝ}

open UniqueCFT (specialDenom specialMap sqLength)
open Stress.Geometry (radius_sq radius_smul radius_pos)
open Equator.Quiet.Sphere (turn)
open QFTInfra.CFT (inversion)

private theorem difference_special {b z w : Point 2}
    (hz : 0 < specialDenom b z) (hw : 0 < specialDenom b w) :
    sqLength (specialMap b z - specialMap b w) =
      sqLength (z-w) / (specialDenom b z * specialDenom b w) := by
  have sub (u v : Point 2) : sqLength (u-v) = sqLength u + sqLength v - 2*(u ⬝ᵥ v) := by
    simp only [sqLength,sub_dotProduct,dotProduct_sub,dotProduct_comm v u]
    ring
  rw [sub,UniqueCFT.sqLength_specialMap hz,UniqueCFT.sqLength_specialMap hw,sub z w]
  simp only [specialMap,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    sub_dotProduct,dotProduct_sub,dotProduct_comm z b]
  field_simp
  simp only [specialDenom,sqLength]
  ring

theorem chart_ratio (b : Point 2) {s : ℝ} (hs : 0 < s) (hx : 0 < specialDenom b x) :
    RatioAt (fun z => s • specialMap b z) (fun z => s/specialDenom b z) x
      (fun y => specialDenom b (x+y)/specialDenom b x) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    rw [div_pos_iff_of_pos_left hs,div_pos_iff_of_pos_right hx]
  · refine ⟨(specialDenom b x)⁻¹ • ((-2:ℝ) • b + (2*sqLength b) • x),
      sqLength b / specialDenom b x,fun y => ?_⟩
    simp only [smul_dotProduct,add_dotProduct,smul_eq_mul]
    field_simp
    simp only [specialDenom,sqLength,add_dotProduct,dotProduct_add,dotProduct_comm y x]
    ring
  intro y hp
  have hy := (div_pos_iff_of_pos_right hx).mp hp
  rw [← smul_sub,radius_smul hs.le,mul_pow,radius_sq,radius_sq]
  have he := difference_special hy hx
  rw [add_sub_cancel_left] at he
  change s^2 * sqLength (specialMap b (x+y) - specialMap b x) =
    (s/specialDenom b x)^2 * sqLength y / _
  rw [he]
  field_simp

theorem turn_ratio (a : Point 2) (hx : 0 < Equator.Quiet.Sphere.factor a x) :
    RatioAt (turn a) (Equator.Quiet.Sphere.factor a) x (fun y => radius (x+y-a)^2 / radius (x-a)^2) := by
  have hc : 0 < 4 + radius a^2 := by positivity
  have h : 0 < radius (x-a)^2 := (div_pos_iff_of_pos_left hc).mp hx
  have hn : radius (x-a) ≠ 0 := fun he => h.ne' (by rw [he]; norm_num)
  refine ⟨?_,?_,?_⟩
  · intro y
    rw [Equator.Quiet.Sphere.factor,div_pos_iff_of_pos_left hc,div_pos_iff_of_pos_right h]
  · refine ⟨(2/radius (x-a)^2) • (x-a),(radius (x-a)^2)⁻¹,fun y => ?_⟩
    rw [add_sub_right_comm x y a,smul_dotProduct,smul_eq_mul]
    field_simp
    simp only [radius_sq,add_dotProduct,dotProduct_add,dotProduct_comm y (x-a)]
    ring
  intro y hp
  have hy := (div_pos_iff_of_pos_right h).mp hp
  have h₁ : x+y-a ≠ 0 := by
    intro he
    simp [he,radius_sq] at hy
  have h₂ : x-a ≠ 0 := by
    intro he
    simp [he,radius_sq] at h
  have he : turn a (x+y) - turn a x =
      (4+radius a^2) • (inversion (x+y-a) - inversion (x-a)) := by
    rw [turn,turn,add_sub_add_right_eq_sub,smul_sub]
  have hi : radius (inversion (x+y-a) - inversion (x-a)) =
      radius ((x+y-a)-(x-a)) / (radius (x+y-a)*radius (x-a)) :=
    UniqueCFT.radius_sub_inversion h₁ h₂
  rw [he,radius_smul hc.le,hi,sub_sub_sub_cancel_right,add_sub_cancel_left,Equator.Quiet.Sphere.factor]
  field_simp [(radius_pos h₁).ne',(radius_pos h₂).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
end

/-! Pull a shrinking mask back through either conformal change of chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem)
open scoped Topology

variable {g : Point 2 → Point 2} {k : Point 2 → ℝ} {x : Point 2}
    {C r : ℝ} {R : Point 2 → ℝ}

open Motion

theorem distorts_mapped (t : ℝ) {s : ℝ} (hs : 0 < s) (x : Point 2) (u : ℝ) :
    Distorts (mapped t s x u) (multiplier t s x u) := by
  refine distorts fun z hz => ?_
  have h := denom_of_multiplier hz
  rw [denominator_special] at h
  let b := (-(u/4)) • atPoint s x
  have hg : mapped t s x u = fun z => chartScale t s x • UniqueCFT.specialMap b z := by
    funext z
    rw [mapped,path_special]
  have hk : multiplier t s x u = fun z => chartScale t s x / UniqueCFT.specialDenom b z := by
    funext z
    rw [multiplier,denominator_special]
  rw [hg,hk]
  exact ⟨_,chart_ratio b (chartScale_pos t hs x) h⟩

theorem distorts_turn (a : Point 2) :
    Distorts (Equator.Quiet.Sphere.turn a) (Equator.Quiet.Sphere.factor a) :=
  distorts fun _ hx => ⟨_,turn_ratio a hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
