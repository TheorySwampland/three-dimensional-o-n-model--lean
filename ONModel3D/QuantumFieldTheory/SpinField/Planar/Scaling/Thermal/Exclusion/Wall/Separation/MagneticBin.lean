module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Bin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit

/-! An atom-free magnetic row is a usable bin. Its finite family
of discontinuities is invisible to the limiting field law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Block (Generates)
open Recovery.Cell (Row read mean)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
  {b : ℕ → Recovery.Cut} {V : Set (Point 2)}

theorem magnetic_bin (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hb : Generates V Q b) (n : ℕ) :
    Bin h l j (fun i σ => Fintype.equivFin (Row n) (read b n (Window.normalized h (j i) σ))) := by
  let e := Fintype.equivFin (Row n)
  have hm (i) : Measurable (Window.normalized h (j i)) :=
    ((lattice_scaled hS (probeUnit ν S p)) _).1
  refine ⟨fun i => (measurable_of_finite e).comp
    ((Cell.measurable_read b n).comp (hm i)),fun k ε hε => ?_⟩
  let E := {ω | e (read b n ω) = k}
  let f := E.indicator (fun _ => (1:ℝ))
  have he : MeasurableSet E :=
    ((measurable_of_finite e).comp (Cell.measurable_read b n)) (measurableSet_singleton k)
  have hf : Measurable f := measurable_const.indicator he
  have hv (ω) : f ω ∈ Set.Icc (0:ℝ) 1 := by
    by_cases ha : ω ∈ E <;> simp [f,ha]
  obtain ⟨G,hg,hl⟩ := field_density Q hf hv hε
  have hc (ω : Field 2) (hw : 0 < Recovery.Limit.weight b n ω) :
      ContinuousAt (fun η => |f η - G η|) ω := by
    have hu : f =ᶠ[𝓝 ω] fun _ => f ω := by
      filter_upwards [Recovery.Limit.locally_constant hw] with η hi
      by_cases hs : e (read b n ω) = k <;> simp [f,E,hi,hs]
    exact ((continuousAt_const.congr hu.symm).sub G.continuous.continuousAt).abs
  have ht := Block.Limit.lattice_integral hS h.limit.1 hb
    (hf.sub G.continuous.measurable).abs hc zero_le_one (fun ω => by
      change ‖|f ω - G ω|‖ ≤ 1
      rw [Real.norm_eq_abs,abs_abs]
      exact abs_le.mpr (by
        constructor <;> linarith only [(hv ω).1,(hv ω).2,(hg ω).1,(hg ω).2]))
  refine ⟨G,?_⟩
  filter_upwards [hj.eventually (ht.eventually (gt_mem_nhds hl))] with i hi
  have hu : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)
  rw [← hu]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
