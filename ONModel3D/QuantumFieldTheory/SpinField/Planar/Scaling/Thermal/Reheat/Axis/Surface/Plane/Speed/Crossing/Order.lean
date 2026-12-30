module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Order
import Mathlib.Tactic.Linarith

/-! Ordered products on the closed forward and reverse strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra

open Set Complex
open Lower.Crossing (act_cont)
open UniqueCFT.Diamond.Domain (TubeAxis)

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (b : ℕ → Band) (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

def clockAxis : TubeAxis (Hilbert b hV ht) where
  act := time b hV ht
  upper x := by
    refine ⟨(probe_clock b hV ht).orbit x, time_continuous b hV ht x, ?_⟩
    intro z hz
    exact ((time b hV ht z).le_of_opNorm_le (time_norm b hV ht hz) x).trans_eq (one_mul _)

variable (s : ℝ)
    (X Y : Hilbert b hV ht →L[ℂ] Hilbert b hV ht) (x y : Hilbert b hV ht)

def plus (z : ℂ) : ℂ :=
  inner ℂ x (time b hV ht (((s : ℂ)-z)*I)
    (X (time b hV ht (z*I) (Y (time b hV ht ((s : ℂ)*I) y)))))

def minus (z : ℂ) : ℂ :=
  inner ℂ x (time b hV ht ((s : ℂ)*I)
    (Y (time b hV ht ((-z)*I) (X (time b hV ht (((s : ℂ)+z)*I) y)))))

theorem plus_continuous : ContinuousOn (plus b hV ht s X Y x y) {z : ℂ | 0 ≤ z.re ∧ z.re ≤ s} := by
  let D := clockAxis b hV ht
  have hfirst := act_cont D (S := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ s}) (p := fun z => z*I)
    (g := fun _ => Y (time b hV ht ((s : ℂ)*I) y))
    (by fun_prop) continuousOn_const (fun z hz => by simpa using hz.1)
  have hsecond := act_cont D (p := fun z => ((s : ℂ)-z)*I) (by fun_prop)
    (X.continuous.comp_continuousOn hfirst) (fun z hz => by simpa using sub_nonneg.mpr hz.2)
  exact (innerSL ℂ x).continuous.comp_continuousOn hsecond

theorem minus_continuous : ContinuousOn (minus b hV ht s X Y x y) {z : ℂ | -s ≤ z.re ∧ z.re ≤ 0} := by
  let D := clockAxis b hV ht
  have hfirst := act_cont D (S := {z : ℂ | -s ≤ z.re ∧ z.re ≤ 0}) (p := fun z => ((s : ℂ)+z)*I)
    (g := fun _ => y) (by fun_prop) continuousOn_const (fun z hz => by
      simpa using (show 0 ≤ s+z.re by linarith only [hz.1]))
  have hsecond := act_cont D (p := fun z => (-z)*I) (by fun_prop)
    (X.continuous.comp_continuousOn hfirst) (fun z hz => by simpa using neg_nonneg.mpr hz.2)
  exact (innerSL ℂ x).continuous.comp_continuousOn
    ((time b hV ht ((s : ℂ)*I)).continuous.comp_continuousOn
      (Y.continuous.comp_continuousOn hsecond))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
