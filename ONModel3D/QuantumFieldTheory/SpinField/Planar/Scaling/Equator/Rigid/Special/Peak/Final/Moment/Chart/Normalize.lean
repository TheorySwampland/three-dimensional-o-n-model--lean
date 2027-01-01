module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Sensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Separate the small amplitude and the spatial envelope before testing the directional derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

theorem normalize {f : Point 2 → ℝ} (hp : 0 < B) (ht : 0 < C)
    (hs : Function.support f ⊆ Metric.closedBall x 1)
    (hb : ∀ y, |f y| ≤ B*C/2)
    (hd : ∀ y z, |f y-f z| ≤ B*C*dist y z^(1/8:ℝ)) :
    ∃ u, Test 1 x u ∧ f = B • (C • u) := by
  have hh := mul_pos hp ht
  refine ⟨fun y => f y / (B*C),⟨?_,?_,?_⟩,?_⟩
  · rw [one_smul]
    exact fun _ h => hs (fun he => h (by simp [he]))
  · intro y
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul]
    exact (hb y).trans (half_le_self hh.le)
  · intro y z
    rw [← sub_div,abs_div,abs_of_pos hh,div_one,div_le_iff₀ hh]
    exact (hd y z).trans_eq (mul_comm ..)
  funext y
  rw [Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_div_cancel₀ _ hh.ne']

theorem drive_test (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω)
    (d : Range 1 ρ L c x m) (hg : Test 1 x g) (hw : 1 ≤ w.f) :
    ∃ u, Test 1 x u ∧ driveTest F (F.source (cut w.f) ω) ω g =
      (tariff K*ρ^(9/4:ℝ)) • (tail L c x • u) := by
  have hp := d.unit.1
  refine normalize (mul_pos (tariff_pos h.price.1) (by positivity))
    (tail_mem d.size c x).1 ?_ (point h s d hg w) (sensor h s d hg hw)
  intro y hy
  have he : g y ≠ 0 := fun hy' => hy (by simp [driveTest,hy'])
  have hl := hg.localized he
  rwa [one_smul] at hl

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
