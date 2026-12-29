module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! A smooth spherical cap selected by stereographic chordal distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Set Real
open QFTInfra.Foundation (Point radius)
open scoped ContDiff

def cap (s : ℝ) (a x : Point 2) : ℝ :=
  smoothTransition (1 - chord a x / s)

def localWeight (Δ s : ℝ) (a x : Point 2) : ℝ :=
  weight (3-Δ) x * cap s a x

theorem cap_mem (s : ℝ) (a x : Point 2) : cap s a x ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem cap_turn (s : ℝ) {a b x : Point 2} (ha : a ≠ b) (hx : x ≠ b) :
    cap s (turn b a) (turn b x) = cap s a x := by
  rw [cap, cap, chord_turn ha hx]

theorem cap_comm (s : ℝ) (a x : Point 2) : cap s a x = cap s x a := by
  have h : radius (a-x) = radius (x-a) := by rw [← neg_sub x a, Stress.Geometry.radius_neg]
  rw [cap, cap, chord, chord, h, mul_comm (1+radius a^2/4)]

theorem cap_center (s : ℝ) (a : Point 2) : cap s a a = 1 := by
  have h : chord a a = 0 := by simp [chord, QFTInfra.Foundation.radius]
  rw [cap,h,zero_div,sub_zero,smoothTransition.one_of_one_le le_rfl]

private theorem smooth_chord (a : Point 2) : ContDiff ℝ ∞ (chord a) := by
  have hρ : ContDiff ℝ ∞ (fun x : Point 2 => radius x^2) := smooth_radius
  have hd : ContDiff ℝ ∞ (fun x : Point 2 =>
      (1+radius a^2/4)*(1+radius x^2/4)) :=
    contDiff_const.mul (contDiff_const.add (hρ.div_const 4))
  unfold chord
  exact (hρ.comp (contDiff_const.sub contDiff_id)).div hd (fun _ => by positivity)

theorem smooth_cap (s : ℝ) (a : Point 2) : ContDiff ℝ ∞ (cap s a) :=
  smoothTransition.contDiff.comp (contDiff_const.sub ((smooth_chord a).div_const s))

theorem smooth_localWeight (Δ s : ℝ) (a : Point 2) : ContDiff ℝ ∞ (localWeight Δ s a) :=
  (smooth_weight (3-Δ)).mul (smooth_cap s a)

theorem continuous_cap (s : ℝ) (x : Point 2) : Continuous (fun a => cap s a x) :=
  (smooth_cap s x).continuous.congr (cap_comm s x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
