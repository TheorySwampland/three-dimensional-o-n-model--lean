module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Rotate.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Turn.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read supporting inequalities in the coordinates of the translated
horizontal ray. The joining point is the common origin for testing
the two pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet

variable {r X a L θ x t : ℝ}

open UniqueCFT.Geometry

def spin (a : ℝ) (z : ℂ) := rotation (Circle.exp (-a)) z

theorem support_spin (r a θ : ℝ) (z : ℂ) :
    support r θ z < r ↔ sin (a-θ)*(spin a z).re + cos (a-θ)*(spin a z).im < rise r θ := by
  obtain ⟨hx,hy⟩ := Turn.coordinates 0 a z
  have hm : mirrorShift 0 (-a) = 0 := by apply Complex.ext <;> simp [mirrorShift]
  simp only [Turn.turn,hm,add_zero,sub_zero] at hx hy
  rw [support,spin,hx,hy,sin_sub,cos_sub,rise]
  constructor <;> intro h <;>
    linarith only [h,congrArg (fun u => u*(cos θ*z.im - sin θ*z.re)) (sin_sq_add_cos_sq a)]

theorem in_corner (hr : 0 < r) (hL : L ∈ Ioc (0:ℝ) (1/2)) (z : ℂ) :
    (rotation (Circle.exp (-L)) z).im < corner r L (rotation (Circle.exp (-L)) z).re ↔
      z ∈ left r L := by
  rw [corner_test hr hL,mem_left_iff_support r z ⟨hL.1,axis_angle_pi hL⟩]
  have hm (θ : ℝ) (ht : θ ∈ Icc 0 L) : L-θ ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  constructor
  · intro h θ ht
    exact (support_spin _ L _ _).mpr (by simpa only [spin,sub_sub_cancel] using h _ (hm _ ht))
  intro h θ ht
  simpa only [spin,sub_sub_cancel] using (support_spin r L _ z).mp (h _ (hm _ ht))

theorem joined_spin (r X : ℝ) (ha : a ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Ioc (0:ℝ) (1/2)) (z : ℂ) :
    z ∈ Quiet.Chord.joined r a X t ↔
      (∀ θ ∈ Icc 0 a, sin θ*(spin a z).re + cos θ*(spin a z).im < rise r (a-θ)) ∧
      (∀ θ ∈ Icc a (a+t), sin θ*(spin a z).re + cos θ*(spin a z).im < rise X (a-θ)) := by
  let v : ℂ := ⟨-z.re,z.im⟩
  have hv (θ : ℝ) : support X θ v = support X (-θ) z := by
    simp only [support,v,sin_neg,cos_neg]
    ring
  have hj : z ∈ Quiet.Chord.joined r a X t ↔ z ∈ left r a ∧ v ∈ left X t := by
    change (_ ∧ z.re < abscissa X t (-z.im)) ↔ _ ∧ (z.im < 0 ∧ _ < -z.re)
    exact ⟨fun h => ⟨h.1,h.1.1,neg_lt_neg h.2⟩,fun h => ⟨h.1,neg_lt_neg_iff.mp h.2.2⟩⟩
  rw [hj,mem_left_iff_support _ _ ⟨ha.1,axis_angle_pi ha⟩,
    mem_left_iff_support _ _ ⟨ht.1,axis_angle_pi ht⟩]
  apply and_congr
  · constructor <;> intro h θ hθ
    · have h' := (support_spin r a _ z).mp
        (h (a-θ) ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩)
      rwa [sub_sub_cancel] at h'
    exact (support_spin r a _ z).mpr (by
      simpa only [sub_sub_cancel] using h (a-θ) ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩)
  constructor <;> intro h θ hθ
  · have h' := h (θ-a) ⟨sub_nonneg.mpr hθ.1,by linarith only [hθ.2]⟩
    rwa [hv,neg_sub,support_spin X a,sub_sub_cancel] at h'
  rw [hv,support_spin X a,sub_neg_eq_add]
  simpa only [show a-(a+θ) = -θ by ring] using
    h (a+θ) ⟨le_add_of_nonneg_right hθ.1,add_le_add_right hθ.2 a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
