module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Channel.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Equivariant

/-! # Moving the continuum report with its public frame

The signal is a scalar in position space. Velocity uses the same
six-dimensional matrix for all sites and both magnetic colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Channel

open Critical MeasureTheory Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open QFTInfra.Foundation Matrix

variable {Q : Tensor} (hQ : Q.transpose * Q = 1)

open Stress.Shear.Net.Law
open StatisticalMechanics.PhaseDiagram

private theorem coordinate (k : ℕ) (a : Spacing) (g : SpinGroup 3)
    (i : Site) (y : Point 2) :
    Grid.turn (spin hQ) (Qᵀ *ᵥ y - Sensor.position k a 0 g i) =
      y - Sensor.position k a 0 (spin hQ * g) i := by
  rw [Sensor.position,Sensor.position,zero_add,zero_add,Grid.turn_mul,Grid.turn_sub,
    Grid.turn_smul,spin_apply,mulVec_mulVec,mul_eq_one_comm.mp hQ,one_mulVec]

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M Δ : ℝ) (a : Spacing)

theorem pos (t : Grid.Net.Public H) (i : Grid.Net.Index k M) :
    (Sensor.table W H k hk M Δ a 0 (act hQ H t)).pos i =
      Q.mulVec ((Sensor.table W H k hk M Δ a 0 t).pos i) :=
  spin_apply hQ _

private theorem signal_sample (g : SpinGroup 3) (i : Site) (u : ℝ) (y : Point 2) :
    Sensor.sample W k hk g u none Δ a (Sensor.position k a 0 g i) (Qᵀ *ᵥ y) =
      Sensor.sample W k hk (spin hQ * g) u none Δ a
        (Sensor.position k a 0 (spin hQ * g) i) y := by
  rw [Sensor.sample_apply,Sensor.sample_apply,Sensor.raw,Sensor.raw,Grid.Window.profile,
    Grid.Window.profile,← Grid.Cube.remove_frame (spin hQ) g,
    Grid.turn_smul (spin hQ),Grid.turn_smul (spin hQ),coordinate hQ]

private theorem velocity_sample (g : SpinGroup 3) (i : Site) (u : ℝ) (b : Chain.Label) (y : Point 2) :
    Sensor.sample W k hk g u (some b) Δ a (Sensor.position k a 0 g i) (Qᵀ *ᵥ y) =
      ∑ c, frame Q b c * Sensor.sample W k hk (spin hQ * g) u (some c) Δ a
        (Sensor.position k a 0 (spin hQ * g) i) y := by
  simp only [Sensor.sample_apply,Sensor.raw]
  rw [profile hQ,Grid.turn_smul,Grid.turn_smul,coordinate hQ,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem signal (t : Grid.Net.Public H) (i : Grid.Net.Index k M)
    (j : Fin 2) (ω : Field 2) :
    (Sensor.table W H k hk M Δ a 0 t).S (i,j) (motion 0 Q hQ ω) =
      (Sensor.table W H k hk M Δ a 0 (act hQ H t)).S (i,j) ω := by
  let g := t.2.1
  let u := H.height t.2.2 i
  change motion 0 Q hQ ω (componentTest j
    (Sensor.sample W k hk g u none Δ a (Sensor.position k a 0 g i))) =
    ω (componentTest j (Sensor.sample W k hk (spin hQ * g) u none Δ a
      (Sensor.position k a 0 (spin hQ * g) i)))
  refine congrArg ω ?_
  apply SchwartzMap.ext
  intro y
  erw [pull_apply,componentTest_apply,componentTest_apply]
  rw [sub_zero,add_zero,signal_sample hQ]

theorem velocity (t : Grid.Net.Public H) (i : Grid.Net.Index k M)
    (b : Chain.Label) (j : Fin 2) (ω : Field 2) :
    (Sensor.table W H k hk M Δ a 0 t).V i b j (motion 0 Q hQ ω) =
      ∑ c, frame Q b c * (Sensor.table W H k hk M Δ a 0 (act hQ H t)).V i c j ω := by
  let g := t.2.1
  let u := H.height t.2.2 i
  let F (c : Chain.Label) := componentTest (N := 2) j
    (Sensor.sample W k hk (spin hQ * g) u (some c) Δ a (Sensor.position k a 0 (spin hQ * g) i))
  change motion 0 Q hQ ω (componentTest j
    (Sensor.sample W k hk g u (some b) Δ a (Sensor.position k a 0 g i))) =
      ∑ c, frame Q b c * ω (F c)
  simp only [← smul_eq_mul,← map_smul,← map_sum]
  refine congrArg ω ?_
  apply SchwartzMap.ext
  intro y
  rw [sum_apply]
  erw [pull_apply,componentTest_apply]
  rw [sub_zero,add_zero,velocity_sample hQ,Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_apply,mul_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Channel
end
