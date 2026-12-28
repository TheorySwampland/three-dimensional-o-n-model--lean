module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Reading

/-!
# A finite simultaneous observation of all rows and two heat steps

The observation uses only a finite set of separated site words.
The set is fixed before choosing the cluster law or a realizing mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Stress.Insertion.Radial (Raw Word lin energy)
open Stress (magneticExtension)
open Critical.Interaction
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line)
open QFTInfra.Foundation

variable {R : SiteWord → ℝ}

open scoped Classical

def scope (s : Finset Row) : Finset SiteWord :=
  s.biUnion fun a => s.biUnion fun b => (Finset.range 3).biUnion fun n => probes n a b

def extend (s : Finset Row) (z : ↥(scope s) → ℝ) (w : SiteWord) : ℝ :=
  if h : w ∈ scope s then z ⟨w,h⟩ else 0

def observation (s : Finset Row) (z : ↥(scope s) → ℝ) :
    Fin 3 → ↥s → ↥s → ℝ :=
  fun n i j => readingAt (extend s z) n.val i.val j.val

theorem observation_apply (s : Finset Row) (R : SiteWord → ℝ) (n : Fin 3) (i j : ↥s) :
    observation s (fun w => R w) n i j = readingAt R n.val i.val j.val := by
  refine reading_congr _ _ _ fun w hw => ?_
  have h : w ∈ scope s := Finset.mem_biUnion.mpr ⟨_,i.property,
    Finset.mem_biUnion.mpr ⟨_,j.property,Finset.mem_biUnion.mpr
      ⟨n.val,Finset.mem_range.mpr n.isLt,hw⟩⟩⟩
  rw [extend,dite_eq_left h]

include hν hS hp in
theorem observation_limit (s : Finset Row) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val)) :
    Tendsto (fun k => observation s (fun w => grid ν S p (a k) w)) atTop
      (𝓝 (fun (n : Fin 3) (i j : ↥s) => ⟪(step d x ^ n.val)
        (combine (template d x) i.val),combine (template d x) j.val⟫_ℝ)) := by
  refine tendsto_pi_nhds.mpr fun n => tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => ?_
  exact (synchronized hν hS hp d n.val i.val j.val x a ha hl).congr
    fun k => (observation_apply s _ n i j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
