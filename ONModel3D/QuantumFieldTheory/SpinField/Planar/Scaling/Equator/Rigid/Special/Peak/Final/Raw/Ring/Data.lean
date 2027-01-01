module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A single physical probe with positive curvature, finite angular
window and a sufficiently narrow moving sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

structure Data where
  F : Frame
  w : Window
  t : ℝ
  s : ℝ
  n : ℝ
  h : ℝ
  ε : ℝ

namespace Data

variable {d : Data}

structure Valid (d : Data) : Prop where
  law : IsFreeBoundaryState betaChi d.F.ν
  space : 0 < d.F.ρ
  bounded : IsBoundedObservable d.F.A
  field : 0 < d.w.f
  time : d.t ∈ Icc (0:ℝ) 1
  curve : 0 < d.s
  window : 0 ≤ d.n
  positive : 0 < d.ε
  small : d.h ≤ exp (-d.n)
  thin : Narrow d.s d.h

def read (d : Data) (u : ℝ) (x : Point 2) :=
  reading d.F d.w d.t d.s u d.ε d.h (Angular.window d.s d.n) x

def slice (d : Data) (R u : ℝ) (x : Point 2) :=
  Angular.shell R x * d.read u x

def band (d : Data) (R : ℝ) := ∫ u in (0:ℝ)..1, ∫ x, d.slice R u x

def value (d : Data) := probe d.F d.w d.t d.s d.ε d.n d.h

theorem value_eq (d : Data) :
    d.value = ∫ u in (0:ℝ)..1, ∫ x, d.read u x := rfl

theorem slice_eq (d : Data) (R u : ℝ) (x : Point 2) :
    d.slice R u x = reading d.F d.w d.t d.s u d.ε d.h
      (Angular.sector d.s d.n R) x := by
  simp only [slice,read,reading,Angular.sector]
  ring

variable (e : d.Valid)
include e

theorem clear (P : Tile) (hs : d.s = P.s) (hh : d.h = P.h) (R : ℝ) :
    P.Clear (Angular.sector d.s d.n R) := by
  intro x _ hx
  rw [← hh,← hs]
  exact (active_gap e.window e.small (left_ne_zero_of_mul hx)).le

theorem continuous {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [FirstCountableTopology A] {U : A → ℝ} {X : A → Point 2} (hu : Continuous U)
    (hx : Continuous X) (hp : ∀ a, 0 ≤ U a) :
    Continuous (fun a => d.read (U a) (X a)) :=
  Final.Continuity.integrand continuous_const continuous_const hx hu
    (fun _ => e.curve) hp e.law e.space e.bounded e.field e.window
    e.thin.positive e.small d.ε

theorem read_continuous (hu : 0 ≤ u) : Continuous (d.read u) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let K := closedBall y 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hh : ContinuousOn (d.read u) K :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous e continuous_const continuous_subtypeVal (fun _ => hu))
  exact hh.continuousAt (closedBall_mem_nhds _ one_pos)

theorem slice_continuous (hu : 0 ≤ u) : Continuous (d.slice R u) :=
  (Angular.shell_smooth R).continuous.mul (read_continuous e hu)

omit e in
theorem slice_compact (hr : 0 < R) (u : ℝ) : HasCompactSupport (d.slice R u) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Point 2) (10*R)) ?_
  intro y hy
  exact mem_closedBall_zero_iff.mpr (Angular.shell_location hr (left_ne_zero_of_mul hy)).2

theorem continuous_spatial (hr : 0 < R) :
    ContinuousOn (fun u => ∫ x, d.slice R u x) (Icc (0:ℝ) 1) := by
  let K := closedBall (0:Point 2) (10*R)
  have hK : IsCompact K := isCompact_closedBall _ _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f := fun u : Icc (0:ℝ) 1 => d.slice R u
  have hc : Continuous (fun p : Icc (0:ℝ) 1 × K => f p.1 p.2) :=
    ((Angular.shell_smooth _).continuous.comp (continuous_subtypeVal.comp continuous_snd)).mul
      (continuous e (continuous_subtypeVal.comp continuous_fst)
        (continuous_subtypeVal.comp continuous_snd) (fun p => p.1.property.1))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Final.Continuity.integrate (μ := volume) (f := f) hK hc).congr fun a =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  by_contra he
  exact hx (mem_closedBall_zero_iff.mpr (Angular.shell_location hr (left_ne_zero_of_mul he)).2)

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
