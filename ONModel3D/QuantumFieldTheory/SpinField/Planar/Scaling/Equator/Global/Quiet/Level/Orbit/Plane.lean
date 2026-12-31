module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A great circle through the pivot becomes the boundary of a
half plane. The two horizontal shoulders have uniform linear
descriptions at all scales of the angular sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Real Set Metric
open Pivot (axis spin spin_zero spin_im spin_delta_im short swing swing_open Shallow Thin)
open Strong.Hinge (arc)

def bottom := {z : ℂ | z.im < 0}
def roof := swing bottom turn
def slope := sin turn / cos turn

theorem bottom_open : IsOpen bottom := isOpen_lt Complex.continuous_im continuous_const
theorem roof_open : IsOpen roof := swing_open bottom_open turn

theorem bottom_arc : bottom = arc (axis 0) 0 := by
  ext z
  simp only [bottom,mem_ofPred_eq,Pivot.lower_iff,Pivot.level,neg_zero,spin_zero,
    zero_mul,zero_div,zero_sub,neg_pos]

theorem roof_arc : roof = arc (axis turn) 0 := by rw [roof,bottom_arc,Pivot.swing_arc]

theorem turn_short : turn ∈ short := by norm_num [turn,short]

theorem cos_bound : 1/2 ≤ cos turn := by
  refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := turn))
  norm_num [turn]

theorem slope_bound : |slope| ≤ 2*turn := by
  have hh : 0 < cos turn := by linarith only [cos_bound]
  rw [slope,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  have hi : |sin turn| ≤ |turn| := abs_sin_le_abs
  rw [abs_of_pos turn_pos] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left cos_bound turn_pos.le]

variable {z : ℂ} {r t a e : ℝ}

theorem roof_iff : z ∈ roof ↔ z.im < slope*z.re := by
  have hh : 0 < cos turn := by linarith only [cos_bound]
  change (spin (-turn) z).im < 0 ↔ _
  rw [spin_im,cos_neg,sin_neg,slope,div_mul_eq_mul_div,lt_div_iff₀ hh]
  constructor <;> intro h <;> linarith only [h]

theorem bottom_shallow (r : ℝ) : Shallow bottom r := by
  refine ⟨fun z _ hz => ?_,fun z _ hz => ?_,fun z _ hz y _ hy => ?_⟩
  · have hh : 0 ≤ z.im := le_of_not_gt hz
    linarith only [hh,norm_nonneg z]
  · linarith only [show z.im < 0 from hz,norm_nonneg z]
  linarith only [show z.im < 0 from hz,show 0 ≤ y.im from le_of_not_gt hy,norm_nonneg (z-y)]

theorem bottom_thin (r : ℝ) : Thin bottom r := by
  constructor
  · intro z hz _
    linarith only [show z.im < 0 from hz,norm_nonneg z]
  intro z hz _
  linarith only [show 0 ≤ z.im from le_of_not_gt hz,norm_nonneg z]

theorem roof_thin (r : ℝ) : Thin roof r := by
  have hh (z : ℂ) : 10^15 * |(spin (-turn) z).im-z.im| ≤ ‖z‖ := by
    have hm := spin_delta_im (-turn) z
    rw [abs_neg,abs_of_pos turn_pos] at hm
    unfold turn at *
    linarith only [hm,norm_nonneg z]
  constructor
  · intro z hz _
    have he := (abs_le.mp (le_refl |(spin (-turn) z).im-z.im|)).1
    linarith only [he,hh z,show (spin (-turn) z).im < 0 from hz]
  intro z hz _
  have he := le_abs_self ((spin (-turn) z).im-z.im)
  linarith only [he,hh z,show 0 ≤ (spin (-turn) z).im from le_of_not_gt hz]

theorem bottom_shoulder (t e : ℝ) (ha : 0 < a) :
    Shoulder bottom (t:ℂ) 1 a e := by
  refine .inr ⟨0,0,by norm_num,by rw [abs_zero]; positivity,fun z _ => ?_⟩
  simp only [bottom,mem_ofPred_eq,coord_imag,Complex.ofReal_im,sub_zero,zero_mul,add_zero]

theorem roof_shoulder (e : ℝ) (ht : 0 ≤ t) (ha : 0 < a) (hh : t ≤ 10^12*a) :
    Shoulder roof (t:ℂ) 1 a e := by
  have hu := slope_bound
  unfold turn at hu
  refine .inr ⟨slope,slope*t,by linarith only [hu],?_,fun z _ => ?_⟩
  · rw [abs_mul,abs_of_nonneg ht]
    linarith only [mul_le_mul_of_nonneg_right hu ht,hh,ha]
  rw [roof_iff,coord_imag,coord_real,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring_nf

theorem route (hr : 0 < r) (g : ℝ) : Route bottom r turn g := by
  refine ⟨bottom_shoulder _ _ (by positivity),?_,?_⟩
  · intro t ht
    have hh := ht.1
    refine ⟨t/10^6,⟨by linarith only [hh],le_rfl⟩,bottom_shoulder _ _ (by positivity),
      roof_shoulder _ hh.le (by positivity) (by linarith only [hh])⟩
  intro t ht e _
  simpa only [Complex.ofReal_zero,roof] using
    roof_shoulder e (le_refl (0:ℝ)) ht.1 (by linarith only [ht.1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
