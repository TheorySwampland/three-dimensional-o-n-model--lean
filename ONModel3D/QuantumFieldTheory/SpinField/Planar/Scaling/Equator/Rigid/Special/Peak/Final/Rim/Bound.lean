module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the optical probe before taking any
pointwise bound on its density. In particular the shell
estimate has no loss as the sensor shrinks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Source.Lattice (siteAt)
variable {f g : Point 2 → ℝ} {x y : Point 2} {B C D K : ℝ} {n : ℕ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

theorem integrable (hh : 0 < h) (t : ℝ) (c : Point 2) : Integrable (Pole.sensor h t c) :=
  ((integrable_comp_smul_iff volume (kernel h) (exp_pos (-t)).ne').mpr
    (kernel_integrable hh)).comp_add_right c

theorem integral (hh : 0 < h) (t : ℝ) (c : Point 2) (hb : Optics.Constants F.ν B)
    (hf : Equator.Quiet.Profile.Insertion.PositiveSource f (B^2)) (ω : Point 2 → ℝ) :
    (∫ y, |driveTest F f ω (Pole.sensor h t c) y|) ≤ B^3 * exp (3*t) := by
  rw [← mass hh t c,← integral_const_mul]
  have hb' := zero_le_one.trans hb.price.1
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((integrable hh t c).const_mul _) (.of_forall fun y => ?_)
  have hp : 0 ≤ Pole.sensor h t c y := kernel_nonneg hh _
  simp only [driveTest,Pi.mul_apply,drive,abs_mul,abs_neg,abs_of_nonneg hp,
    abs_of_nonneg (hf.range y).1]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (hb.slope _) (hf.range y).2 (hf.range y).1 hb').trans_eq
    (by ring)) hp

def loss (B E K : ℝ) := (B^3 * exp (3:ℝ)) * (Boundary.shellCost B E 6 * K)

theorem Data.bound (a : Data F w B E h t s c) (hρ : 0 < F.ρ)
    (ht : t ≤ 1) (hk : 0 ≤ K) (hp : Separated F (B^2) K) :
    |Dilation.cost F w h t s c| ≤ loss B E K * w.f^(-(1/4:ℝ)) := by
  have hb := a.constant
  have he := Dilation.data hb.free (Dilation.window w c)
    (Phase.window a.edge.pos c).2 a.light.length_continuous c
  have hi := drive_integrable hb.free (Phase.window a.edge.pos c).1
    (Phase.window a.edge.pos c).2 a.light.length_continuous (Phase.sensor h t c)
  have hf := a.light.positive hb a.edge.pos c
  have hh := a.light.field_continuous hb.free w c
  have hv := hp.field hρ hk hf hh he.1 he.2 hi (fun x hx y hy =>
    a.distance (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hy))
  refine hv.trans ?_
  have hc := (integral a.small.1 t c hb hf (Single.length t s c)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ht] : 3*t ≤ 3))
      (pow_nonneg (zero_le_one.trans hb.price.1) 3))
  have h₀ := zero_le_one.trans hb.price.1
  exact (mul_le_mul hc (mul_le_mul_of_nonneg_right a.edge_bound hk)
    (mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hk)
    (by positivity)).trans_eq (by unfold loss; ring)

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
