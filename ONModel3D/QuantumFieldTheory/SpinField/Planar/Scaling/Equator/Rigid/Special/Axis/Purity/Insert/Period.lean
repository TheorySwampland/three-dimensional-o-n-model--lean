module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Tracking
import Mathlib.Tactic.Ring

/-! Sample each point by first removing whole multiples of a fixed length
and then rounding the remainder. Adding the length in any coordinate now
moves the sample by an exact even lattice displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (slide)
open Planar.Stress (position)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Grid

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

def remainder (w : ℝ) (x : Location) : Location :=
  fun j => x j - w * ⌊x j / w⌋

/-- A choice of sites with an exact period in each direction. -/
def aligned (w : ℝ) (i : ℕ) (x : Location) : Site := fun j =>
  ((2*count t w i : ℕ) : ℤ) * ⌊x j / w⌋ + g.cell i (remainder w x) j

/-- Lattice displacement representing a step of length w in direction k. -/
def advance (t : ℕ → ℝ) (w : ℝ) (i : ℕ) (k : Fin 3) : Site :=
  Pi.single k ((2*count t w i : ℕ) : ℤ)

variable {w : ℝ}

theorem follows_aligned (hw : 0 < w) : g.Follows (g.aligned w) := by
  intro x _
  have hd := tendsto_pi_nhds.mp (g.track_time hw.le) 0
  simp only [Pi.smul_apply,QFTInfra.CFT.axis,Pi.single_eq_same,smul_eq_mul,mul_one] at hd
  have hc := g.follows_cell (remainder w x) (Set.mem_univ _)
  refine tendsto_pi_nhds.mpr fun j => ?_
  have hj := (hd.mul_const (⌊x j / w⌋ : ℝ)).add (tendsto_pi_nhds.mp hc j)
  rw [remainder,add_sub_cancel] at hj
  refine hj.congr fun i => ?_
  simp only [aligned,position,lift,Pi.single_eq_same,Int.cast_add,Int.cast_mul]
  ring

private theorem tiles (hw : 0 < w) (x : ℝ) :
    ⌊(x+w)/w⌋ = ⌊x/w⌋ + 1 := by
  rw [add_div,div_self hw.ne',Int.floor_add_one]

private theorem remainder_add (hw : 0 < w) (x : Location) (k : Fin 3) :
    remainder w (x + w • QFTInfra.CFT.axis k) = remainder w x := by
  funext j
  by_cases h : j = k
  · subst j
    simp only [remainder,Pi.add_apply,Pi.smul_apply,QFTInfra.CFT.axis,Pi.single_eq_same,
      smul_eq_mul,mul_one,tiles hw,Int.cast_add,Int.cast_one]
    ring
  simp [remainder,QFTInfra.CFT.axis,h]

theorem aligned_add (hw : 0 < w) (i : ℕ) (x : Location) (k : Fin 3) :
    g.aligned w i (x + w • QFTInfra.CFT.axis k) = advance t w i k + g.aligned w i x := by
  funext j
  simp only [aligned,remainder_add hw,advance,Pi.add_apply]
  by_cases h : j = k
  · subst j
    simp only [Pi.smul_apply,QFTInfra.CFT.axis,Pi.single_eq_same,smul_eq_mul,mul_one,tiles hw]
    ring
  simp [QFTInfra.CFT.axis,h]

theorem aligned_slide (hw : 0 < w) (i : ℕ) (k : Fin 3) (Z : Table) :
    g.read (g.aligned w) (slide k w Z) i =
      fun σ => g.read (g.aligned w) Z i (StatisticalMechanics.shift (advance t w i k) σ) := by
  rw [read,read,slide,sample_push]
  have h : g.aligned w i ∘ (fun x => x + w • QFTInfra.CFT.axis k) =
      (fun u => advance t w i k + u) ∘ g.aligned w i := funext fun x => g.aligned_add hw i x k
  rw [h]
  rfl

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
