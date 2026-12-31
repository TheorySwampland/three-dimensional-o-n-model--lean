module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translate a disk by the transverse displacement of the stress.
The translated disk lies in a coordinate half-plane separated from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation

open Critical Filter MeasureTheory NonGaussian Metric
open Equator.Loop.Time.Light.Plane (nested_le localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Thermal.Dose.Transport.Physical (disc)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Pulse (develop position shadow)
open Radial (travel space_move develop_norm position_place time_place)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

theorem distant {z : ℂ} {s a : ℝ} (hs : 0 < s) (ha : 40*a < s/100) (hz : 4*s ≤ ‖z‖) :
    (∀ y ∈ ball (-z) a, s/4 ≤ y.re) ∨ (∀ y ∈ ball (-z) a, y.re ≤ -(s/4)) ∨
    (∀ y ∈ ball (-z) a, s/4 ≤ y.im) ∨ ∀ y ∈ ball (-z) a, y.im ≤ -(s/4) := by
  have hxy {y : ℂ} (hy : y ∈ ball (-z) a) : |y.re+z.re| < a ∧ |y.im+z.im| < a := by
    rw [mem_ball,dist_eq_norm,sub_neg_eq_add] at hy
    rw [← Complex.add_re,← Complex.add_im]
    exact ⟨(Complex.abs_re_le_norm _).trans_lt hy,(Complex.abs_im_le_norm _).trans_lt hy⟩
  have h : s ≤ |z.re| ∨ s ≤ |z.im| := by
    by_contra! hn
    linarith only [hn.1,hn.2,hz,Complex.norm_le_abs_re_add_abs_im z,hs]
  rcases h with h|h
  · rcases le_abs.mp h with h|h
    · exact Or.inr (Or.inl (fun _ hy => by linarith only [h,hs,ha,(abs_lt.mp (hxy hy).1).2]))
    · exact Or.inl (fun _ hy => by linarith only [h,hs,ha,(abs_lt.mp (hxy hy).1).1])
  · right; right
    rcases le_abs.mp h with h|h
    · exact Or.inr (fun _ hy => by linarith only [h,hs,ha,(abs_lt.mp (hxy hy).2).2])
    · exact Or.inl (fun _ hy => by linarith only [h,hs,ha,(abs_lt.mp (hxy hy).2).1])

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)

local notation "N" => localNet hν (nested_le U hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "G" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale

include d in
theorem move_disk {a : ℝ} {A : Hilbert hν (nested_le U hW) g.tends →L[ℂ]
    Hilbert hν (nested_le U hW) g.tends} (hA : A ∈ N (disc a)) (z : ℂ) :
    (R (0,-z)).conjStarAlgEquiv A ∈ N (ball (-z) a) := by
  have hp (D : Set ℂ) (ho : IsOpen D) : planeNet (G).net D = N D :=
    (Axis.Trace.actual_grid hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale).plane ho
  have ha : IsOpen (disc a) := isOpen_ball
  rw [← hp _ ha,planeNet_open _ ha] at hA
  rw [← hp _ isOpen_ball,planeNet_open _ isOpen_ball]
  refine space_move d.space (0,-z) (fun q hq => develop_norm fun y hy => ?_) hA
  rw [position_place,time_place] at hy
  have hh : y+z ∈ disc a := by
    refine hq (show y+z ∈ shadow q from ?_)
    change y+z ∈ closedBall _ _
    rw [mem_closedBall,dist_eq_norm]
    change ‖y-(position q + -z)‖ ≤ |UniqueCFT.Geometry.Pulse.time q + 0| at hy
    rwa [show y+z-position q = y-(position q + -z) by ring,← add_zero (UniqueCFT.Geometry.Pulse.time q)]
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add]
  exact mem_ball_zero_iff.mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation
end
