module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A transported sensor is locally smooth in all three moving
parameters and in position. At a pole, its support remains
strictly away from both the zero image and the escaping branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter MeasureTheory Real Set Motion
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (kernel kernel_smooth kernel_zero)
open Critical
open scoped Topology ContDiff

def sensor (h : ℝ) (s : Point 2 × ℝ × ℝ) (y : Point 2) :=
  kernel h (path s.1 (s.2.1 • y) s.2.2 - s.1)

variable {h : ℝ} {s : Point 2 × ℝ × ℝ}

theorem sensor_regular (hh : 0 < h) (hs : h < ‖s.1‖) (y : Point 2) :
    ContDiffAt ℝ 1 (Function.uncurry (sensor h)) (s,y) := by
  let q := fun a : (Point 2 × ℝ × ℝ) × Point 2 => a.1.1
  let p := fun a : (Point 2 × ℝ × ℝ) × Point 2 => a.1.2.1 • a.2
  let v := fun a : (Point 2 × ℝ × ℝ) × Point 2 => a.1.2.2
  let d := fun a => denominator (q a) (p a) (v a)
  have hq : ContDiff ℝ 1 q := contDiff_fst.comp contDiff_fst
  have hp : ContDiff ℝ 1 p := by unfold p; fun_prop
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  have hn : ContDiff ℝ 1 (fun a => quadratic (p a)) := by
    simp only [quadratic_dot,dotProduct]
    fun_prop
  have hd : ContDiff ℝ 1 d := by
    simp only [d,denominator,quadratic_dot,dotProduct]
    fun_prop
  by_cases he : d (s,y) = 0
  · have hy : p (s,y) ≠ 0 := by
      intro hz
      simp [d,denominator,hz,quadratic,radius] at he
    have ha : 0 < quadratic (p (s,y)) :=
      div_pos (pow_pos (Stress.Geometry.radius_pos hy) 2) (by norm_num)
    have hz : ∀ᶠ a in 𝓝 (s,y),
        (‖q a‖ + h)^2 * d a < quadratic (p a) :=
      (((hq.continuous.norm.add continuous_const).pow 2).mul hd.continuous).continuousAt.eventually_lt
        hn.continuous.continuousAt (by simpa [he] using ha)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hz,(hq.continuous.norm.tendsto (s,y)).eventually_const_le hs] with a hi hj
    change kernel h (path (q a) (p a) (v a) - q a) = 0
    apply kernel_zero hh
    rcases (denominator_nonneg (q a) (p a) (v a)).eq_or_lt with ht|ht
    · rw [path,← ht,inv_zero,zero_smul,zero_sub,norm_neg]
      exact hj
    by_contra! hb
    have hm := (norm_le_norm_sub_add (path (q a) (p a) (v a)) (q a)).trans
      ((add_le_add hb.le le_rfl).trans_eq (add_comm ..))
    have hi' := (quadratic_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) hm 2)
    rw [quadratic_path,div_le_iff₀ ht] at hi'
    exact hi.not_ge hi'
  have hb := hp.add ((hv.mul hn).smul hq)
  exact ((kernel_smooth h).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp (s,y)
    (((hd.contDiffAt.inv he).smul hb.contDiffAt).sub hq.contDiffAt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
