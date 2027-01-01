module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Moving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The full delay interval fits in the visiting chart. Even
after changing units the cutoff contains the screening ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C R B : ℝ}

open Seam (Scheme Receiver Room resize rebase)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {δ C₀ γ : ℝ}

theorem narrow (hr : s.Room r δ C₀) (hd : δ ≤ 1/64) :
    4*r.b_x ≤ 1/4 := by
  have hh := hr.outer.2.trans (mul_le_mul_of_nonneg_right hd hr.exponent.1.le)
  have hi := hr.inner.2.trans (mul_le_mul_of_nonneg_right hd hr.outer.1.le)
  have hf := hr.field.2.trans (mul_le_mul_of_nonneg_right hd hr.inner.1.le)
  have hs := hr.sensor.2.trans (mul_le_mul_of_nonneg_right hd hr.field.1.le)
  have hx := hr.annulus.2.trans (mul_le_mul_of_nonneg_right hd hr.sensor.1.le)
  linarith only [hr.exponent.2,hd,hh,hi,hf,hs,hx]

theorem geometry (hr : s.Room r δ C₀) (hd : δ ≤ 1/64)
    (hm : 0 ≤ M) (hm' : 1 ≤ r.b_x*M)
    (hw : w = Window.shrink r.b₂ r.b r.b₄ r.b_f r.C M)
    (hσ : σ ∈ Ioc (0:ℝ) 1) (hL : L ≤ exp (r.b_x*M/4))
    (hx : ‖x‖ ≤ exp (r.b_x*M)) (hv : v ∈ Icc 0 (log (D σ x))) :
    v ≤ M/4 ∧ 8*v ≤ s.initial.g.c*M ∧ w.v ≤ exp (-v)*w.u ∧
    L ≤ exp (-v)*w.f ∧ L/16*1 ≤ exp (r.b_f*M) := by
  have ht := clock hσ hm' hx hv.2
  have h₁ : v ≤ 4*r.b_x*M := by linarith only [ht,hm']
  have h₂ := mul_le_mul_of_nonneg_right (narrow hr hd) hm
  have h₃ := mul_le_mul_of_nonneg_right (Seam.ratios hr hd).2.2.2 hm
  obtain ⟨_,hu,ha,_⟩ := Seam.interval hr hd hm ⟨hv.1,h₁⟩ hw
  refine ⟨by linarith only [h₁,h₂],hu,ha,hL.trans ?_,?_⟩
  · rw [hw,Window.shrink]
    simp only [← exp_add,exp_le_exp]
    linarith only [ht,h₃,hm']
  have hl := hL.trans (exp_le_exp.mpr (by linarith only [h₃,hm'] : r.b_x*M/4 ≤ r.b_f*M))
  linarith only [hl,exp_pos (r.b_f*M)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
