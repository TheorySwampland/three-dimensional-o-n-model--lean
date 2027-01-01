module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cylinder

/-! Realize a fixed graph at the real law by a bounded field function and keep all the tested high-complexity estimates on the same subsequence. -/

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

variable (hS : IsRawField S) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ i, IsBoundedObservable (X i))
    (h : Guard ν S z a X O B)

include hS hl hU hX h in
theorem Guard.density (hB : 0 ≤ B) :
    ∃ v : Field 2 → ℝ, Measurable v ∧ (∀ ω, |v ω| ≤ B) ∧
      ∀ Y ∈ views O, Tendsto (response ν S z a X Y) (U : Filter ℕ)
        (𝓝 (∫ ω, Y ω * v ω ∂μ.toMeasure)) := by
  obtain ⟨L,hh⟩ := Guard.linear hS hl hU hX h
  have hs (Y : views O) : Measurable Y.val ∧ ∃ M : ℝ, ∀ ω, |Y.val ω| ≤ M := by
    obtain ⟨hc,_,hb⟩ := Y.property
    exact ⟨hc.measurable,hb⟩
  obtain ⟨v,hm,hv,he⟩ := Stress.Fixed.WallDensity.exists_density_of_bound
    (μ := μ.toMeasure) (views O) L hs hB (fun Y => (hh Y).2)
  refine ⟨v,hm,hv,fun Y hY => ?_⟩
  have ht := (hh ⟨Y,hY⟩).1
  rw [he] at ht
  simp only [mul_comm (v _)] at ht
  exact ht

include hS hl hU hX h in
theorem Guard.paired (hB : 0 ≤ B) {C : ℝ}
    (ht : ∀ Y, Cylinder O Y → (∀ ω, |Y ω| ≤ 1) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, |response ν S z a X Y i| ≤ C + ε) :
    ∃ v : Field 2 → ℝ, Measurable v ∧ (∀ ω, |v ω| ≤ B) ∧
      (∀ Y ∈ views O, Tendsto (response ν S z a X Y) (U : Filter ℕ)
        (𝓝 (∫ ω, Y ω * v ω ∂μ.toMeasure))) ∧ CylinderBound μ O v C := by
  obtain ⟨v,hm,hv,he⟩ := Guard.density hS hl hU hX h hB
  exact ⟨v,hm,hv,he,fun Y hY hy => le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (he Y (cylinder_view hY)).abs ((ht Y hY hy ε hε).filter_mono hU)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
