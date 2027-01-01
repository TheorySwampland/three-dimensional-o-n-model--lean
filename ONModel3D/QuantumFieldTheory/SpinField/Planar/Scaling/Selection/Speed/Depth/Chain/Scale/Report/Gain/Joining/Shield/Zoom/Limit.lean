module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Classes

/-! An actual first-moment estimate on microscopic readings gives a linear functional bounded by the first moment under the limiting field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info)
open Stress.Fixed (Observable IsBoundedObservable)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {O : Set (Point 2)}
    {X : ℕ → Observable} {Y : Field 2 → ℝ} {B : ℝ} {U : Ultrafilter ℕ}

def response (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (X : ℕ → Observable) (Y : Field 2 → ℝ) (i : ℕ) :=
  ∫ σ, X i σ * project S z (a i) Y σ ∂ν.toMeasure

def Guard (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (X : ℕ → Observable) (O : Set (Point 2)) (B : ℝ) :=
  ∀ Y ∈ views O, ∀ᶠ i in atTop,
    |response ν S z a X Y i| ≤ B * ∫ σ, |project S z (a i) Y σ| ∂ν.toMeasure

variable (hS : IsRawField S) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ i, IsBoundedObservable (X i))
    (h : Guard ν S z a X O B)

include hS hl hU h in
theorem Guard.limit (hY : Y ∈ views O) :
    Tendsto (response ν S z a X Y) (U : Filter ℕ)
      (𝓝 (limUnder (U : Filter ℕ) (response ν S z a X Y))) ∧
    |limUnder (U : Filter ℕ) (response ν S z a X Y)| ≤ B * ∫ ω, |Y ω| ∂μ.toMeasure := by
  let C := B * ∫ ω, |Y ω| ∂μ.toMeasure
  let f := response ν S z a X Y
  have ht := ((project_limit hS hl hY).const_mul B).mono_left hU
  have he := (h Y hY).filter_mono hU
  have hm : Set.Icc (-(C+1)) (C+1) ∈ U.map f := by
    refine Ultrafilter.mem_map.mpr ?_
    filter_upwards [he,ht.eventually_le_const (lt_add_one C)] with i hi hh
    exact abs_le.mp (hi.trans hh)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have hf : Tendsto f (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) f)) :=
    tendsto_nhds_limUnder ⟨a,ha⟩
  exact ⟨hf,le_of_tendsto_of_tendsto hf.abs ht he⟩

include hS hl hU hX h in
theorem Guard.linear :
    ∃ L : views O →ₗ[ℝ] ℝ, ∀ Y : views O,
      Tendsto (response ν S z a X Y.val) (U : Filter ℕ) (𝓝 (L Y)) ∧
      |L Y| ≤ B * ∫ ω, |Y.val ω| ∂μ.toMeasure := by
  let f := fun Y : views O => limUnder (U : Filter ℕ) (response ν S z a X Y.val)
  have hf (Y : views O) := Guard.limit hS hl hU h Y.property
  have hi (Y : views O) (i) :=
    ((hX i).mul (bounded_project hS z (a i) Y.property)).integrable ν
  refine ⟨{toFun := f, map_add' := ?_, map_smul' := ?_},hf⟩
  · intro Y Z
    refine tendsto_nhds_unique (hf (Y+Z)).1
      (((hf Y).1.add (hf Z).1).congr fun i => ?_)
    change (∫ σ, X i σ * project S z (a i) Y.val σ ∂ν.toMeasure) +
      (∫ σ, X i σ * project S z (a i) Z.val σ ∂ν.toMeasure) =
      ∫ σ, X i σ * (project S z (a i) Y.val σ + project S z (a i) Z.val σ) ∂ν.toMeasure
    simp only [mul_add]
    exact (integral_add (hi Y i) (hi Z i)).symm
  intro c Y
  refine tendsto_nhds_unique (hf (c • Y)).1 (((hf Y).1.const_mul c).congr fun i => ?_)
  change c * (∫ σ, X i σ * project S z (a i) Y.val σ ∂ν.toMeasure) =
      ∫ σ, X i σ * (c * project S z (a i) Y.val σ) ∂ν.toMeasure
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
