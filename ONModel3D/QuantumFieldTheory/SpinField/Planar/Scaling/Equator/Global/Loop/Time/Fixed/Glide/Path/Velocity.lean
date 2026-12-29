module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Edge
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Joint measurability and nonnegative speed for the two corner motions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Real Set MeasureTheory
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet

variable {r s X L t : ℝ}

theorem measurable_radial (L : ℝ) : Measurable (Function.uncurry (fun s x => radial s L x)) :=
  measurable_velS measurable_fst measurable_const measurable_const measurable_snd

theorem measurable_speed (r X L : ℝ) : Measurable (Function.uncurry (speed r X L)) := by
  have ha : Measurable (fun p : ℝ × ℝ => L-p.1) := by fun_prop
  have hx : Measurable (fun p : ℝ × ℝ => p.2-jointX X L (L-p.1)) := by
    unfold jointX
    fun_prop
  have hθ := measurable_phase (s := fun _ => r) (u := fun _ => 0)
    measurable_const measurable_const ha hx
  exact (measurable_const.mul (measurable_sin.comp (ha.sub hθ))).div (measurable_cos.comp hθ)

theorem radial_bounds (hL : L ∈ Ioc (0:ℝ) (1/2)) (x : ℝ) :
    radial s L x ∈ Icc 0 1 :=
  velS_bounds (Ioc_subset_Icc_self hL) s 0 x

theorem speed_bounds (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) (x : ℝ) :
    speed r X L t x ∈ Icc 0 (X-r) := by
  let a := L-t
  let θ := normal r a (x-jointX X L a)
  have ha := turn_range hL ht
  have hθ : θ ∈ Icc 0 a := phase_mem ha r 0 _
  have hc := cos_lower (show θ ∈ Icc 0 (1/2:ℝ) from ⟨hθ.1,hθ.2.trans ha.2⟩)
  have hc' : 0 < cos θ := (by norm_num : (0:ℝ) < 1/2).trans_le hc
  have hd : a-θ ∈ Icc 0 (1/2:ℝ) := ⟨sub_nonneg.mpr hθ.2,(sub_le_self _ hθ.1).trans ha.2⟩
  change (X-r)*sin (a-θ)/cos θ ∈ Icc 0 (X-r)
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hX) (angle_sin hd)) hc'.le,
    (div_le_iff₀ hc').mpr (mul_le_mul_of_nonneg_left
      ((sin_le hd.1).trans (hd.2.trans hc)) (sub_nonneg.mpr hX))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
