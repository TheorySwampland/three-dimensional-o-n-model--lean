module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.Tactic.Linarith

/-! The exterior tests used at the point-word limit are continuous bounded functions of the local magnetic record. -/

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

def views (O : Set (Point 2)) : Submodule ℝ (Field 2 → ℝ) where
  carrier := {Y | Continuous Y ∧ Measurable[info O] Y ∧ ∃ M : ℝ, ∀ ω, |Y ω| ≤ M}
  zero_mem' := by
    let : MeasurableSpace (Field 2) := info O
    exact ⟨continuous_const,measurable_const,0,fun _ => abs_zero.le⟩
  add_mem' := by
    rintro f g ⟨hf,hm,A,ha⟩ ⟨hg,hn,B,hb⟩
    let : MeasurableSpace (Field 2) := info O
    exact ⟨hf.add hg,hm.add hn,A+B,fun ω => (abs_add_le _ _).trans (add_le_add (ha ω) (hb ω))⟩
  smul_mem' := by
    rintro c f ⟨hf,hm,A,ha⟩
    let : MeasurableSpace (Field 2) := info O
    refine ⟨continuous_const.mul hf,measurable_const.mul hm,|c| * A,fun ω => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha ω) (abs_nonneg c)

theorem cylinder_view (hY : Cylinder O Y) : Y ∈ views O := by
  obtain ⟨C,_,hh⟩ := hY.bounded
  exact ⟨hY.continuous,hY.measurable,C,fun ω => (Real.norm_eq_abs _).symm.trans_le (hh ω)⟩

def project (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing)
    (Y : Field 2 → ℝ) : Observable := fun σ => Y ((z a).val • S a σ)

theorem bounded_project (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (hY : Y ∈ views O) : IsBoundedObservable (project S z a Y) := by
  obtain ⟨hc,_,C,h⟩ := hY
  exact ⟨hc.measurable.comp (lattice_scaled hS z a).1,C,
    fun σ => (Real.norm_eq_abs _).trans_le (h _)⟩

theorem project_limit (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (hY : Y ∈ views O) :
    Tendsto (fun i => ∫ σ, |project S z (a i) Y σ| ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, |Y ω| ∂μ.toMeasure)) := by
  obtain ⟨hc,_,C,h⟩ := hY
  let G := BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => |Y ω|)
    hc.abs C (fun ω => (Real.norm_of_nonneg (abs_nonneg _)).trans_le (h ω))
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl G).congr fun i => ?_
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    (lattice_scaled hS z (a i)).1.aemeasurable G.continuous.aestronglyMeasurable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
