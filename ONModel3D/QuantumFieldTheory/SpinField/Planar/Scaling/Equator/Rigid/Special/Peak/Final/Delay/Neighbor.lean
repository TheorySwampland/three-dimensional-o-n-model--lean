module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A common local slope on neighboring logarithmic scales yields a uniform first variation without assigning a value at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

variable {t u : ℝ}

def slope (f : ℝ → ℝ) (t : ℝ) := f (exp (-t))/exp (-t)

def fade (t : ℝ) := exp (-(3/4*t))

def Adjacent (f : ℝ → ℝ) (T x E : ℝ) :=
  ∀ t ∈ Icc T x, ∃ b : ℝ, ∀ u ∈ Icc t (min (t+1) x), |slope f u-b| ≤ E*fade t

def sumFactor := 2/(1-fade 1)

theorem fade_pos (t : ℝ) : 0 < fade t := exp_pos _

theorem fade_le (ht : 0 ≤ t) : fade t ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [ht])

theorem fade_next (t : ℝ) : fade (t+1) = fade t * fade 1 := by
  unfold fade
  rw [← exp_add]
  ring_nf

theorem sumFactor_bound : 2 ≤ sumFactor := by
  have hh : fade 1 < 1 := exp_lt_one_iff.mpr (by norm_num)
  rw [sumFactor,le_div_iff₀ (sub_pos.mpr hh)]
  linarith only [fade_pos 1]

theorem sumFactor_eq : 2 + sumFactor*fade 1 = sumFactor := by
  have hh : fade 1 < 1 := exp_lt_one_iff.mpr (by norm_num)
  unfold sumFactor
  field_simp
  ring

theorem Adjacent.change {f : ℝ → ℝ} {T x E : ℝ} (h : Adjacent f T x E)
    (ht : t ∈ Icc T x) (hu : u ∈ Icc t (min (t+1) x)) :
    |slope f t-slope f u| ≤ 2*E*fade t := by
  obtain ⟨b,hb⟩ := h t ht
  have he := hb t ⟨le_rfl,hu.1.trans hu.2⟩
  have hi := hb u hu
  rw [abs_sub_comm] at hi
  exact (abs_sub_le _ b _).trans ((add_le_add he hi).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
