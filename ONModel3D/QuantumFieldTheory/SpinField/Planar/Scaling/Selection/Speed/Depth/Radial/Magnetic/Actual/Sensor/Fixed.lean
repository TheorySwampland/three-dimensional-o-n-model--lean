module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Bound
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! The stationary detector is a lattice sum of continuous linear
readings. Absolute summability permits exchanging the low delay
and the lattice site before using the center potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert project positive)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Predict (stationary reading)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {N m : ℕ} {K : Channel (width m) A} {p : Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hk : K.push p = p) (hh : Homogeneous p) (D : Detector A X) (hN : D.sites ⊆ box N)

def probe (j : ℕ) (u : Site) : Hilbert p →L[ℝ] X :=
  ∑ x : Word A N, ((innerSL ℝ (stationary hk (point x) j)).comp
    (translate hh u)).smulRight (D.test (project hN x))

theorem probe_apply (j : ℕ) (u : Site) (V : Hilbert p) :
    probe hk hh D hN j u V = ∑ x : Word A N,
      ⟪stationary hk (point x) j,translate hh u V⟫ • D.test (project hN x) := by
  simp only [probe,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,innerSL_apply_apply]

theorem probe_sum (j : ℕ) (V : Hilbert p)
    (h : ∀ x : Word A N, Summable fun u => ⟪stationary hk (point x) j,translate hh u V⟫) :
    ∑' u, probe hk hh D hN j u V =
      ∑ x : Word A N, reading hk hh (point x) j V • D.test (project hN x) := by
  simp_rw [probe_apply]
  rw [Summable.tsum_finsetSum fun x _ => (h x).smul_const (D.test (project hN x))]
  exact sum_congr rfl fun x _ => ((h x).hasSum.smul_const (D.test (project hN x))).tsum_eq

variable {I : Type} [Fintype I] (L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p)

def column (j k : ℕ) (u : Site) : (I → ℝ) →L[ℝ] X :=
  (probe hk hh D hN j u).comp (L k).toContinuousLinearMap

theorem column_apply (j k : ℕ) (u : Site) (v : I → ℝ) :
    column hk hh D hN L j k u v = probe hk hh D hN j u (L k v) := by
  rw [column,ContinuousLinearMap.comp_apply]
  rfl

def panel (j k : ℕ) : (I → ℝ) →L[ℝ] X := ∑' u, column hk hh D hN L j k u

def Absolute : Prop :=
  ∀ j, Summable (Function.uncurry (column hk hh D hN L j))

variable {hk hh D hN L} [CompleteSpace X]

theorem Absolute.panel_apply (h : Absolute hk hh D hN L) (j k : ℕ) (v : I → ℝ) :
    panel hk hh D hN L j k v =
      ∑' u, probe hk hh D hN j u (L k v) := by
  have hs : Summable (column hk hh D hN L j k) := (h j).prod_factor k
  have he := (ContinuousLinearMap.apply ℝ X v).map_tsum hs
  simp_rw [panel,← column_apply]
  exact he

theorem Absolute.panel_sum (h : Absolute hk hh D hN L) (j : ℕ) (v : I → ℝ)
    (hv : Summable fun k => L k v) :
    ∑' k, panel hk hh D hN L j k v =
      ∑' u, probe hk hh D hN j u (∑' k, L k v) := by
  have hs : Summable (Function.uncurry fun k u => probe hk hh D hN j u (L k v)) := by
    simp_rw [← column_apply]
    exact ((ContinuousLinearMap.apply ℝ X v).hasSum (h j).hasSum).summable
  simp_rw [h.panel_apply,ContinuousLinearMap.map_tsum _ hv]
  exact hs.tsum_comm.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
