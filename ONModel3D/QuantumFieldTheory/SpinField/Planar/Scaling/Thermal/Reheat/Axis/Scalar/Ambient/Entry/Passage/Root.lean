module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Bundle

/-! The centered thermal root converges in mean square without separating the two samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage

open Critical Filter MeasureTheory
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law.Limit
open scoped OnePoint Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsFiniteMeasure ρ]
    {D : Type} [Fintype D]
    {X : ℕ → Ξ → D → ℝ} {Y : Ξ → D → ℝ}

variable {I : Type} [Fintype I]

def centered (q : ProbabilityMeasure (Data I)) (T : Grid.Table I) (M : ℝ) (w : Weight I)
    (x : Data I) : ℝ :=
  root q T M w x - ∫ y, root q T M w y ∂q.toMeasure

theorem centered_limit {p : ℕ → ProbabilityMeasure (Data I)} {q : ProbabilityMeasure (Data I)}
    {A : ℕ → Ξ → Data I} {Z : Ξ → Data I}
    (h : Joint p q) (hA : ∀ n, MeasurePreserving (A n) ρ (p n).toMeasure)
    (hZ : MeasurePreserving Z ρ q.toMeasure)
    (ha : ∀ i, TendstoInMeasure ρ (fun n ξ => A n ξ i) atTop (fun ξ => Z ξ i))
    (T : Grid.Table I) (M : ℝ) (w : Weight I) :
    Tendsto (fun n => ∫ ξ, (centered (p n) T M w (A n ξ) - centered q T M w (Z ξ))^2 ∂ρ)
      atTop (𝓝 0) := by
  obtain ⟨P,c,B,hP,hq,hp⟩ := h.path
  have hm : ∀ᶠ n : ℕ in atTop, MeasurePreserving (A n) ρ (P n).toMeasure := by
    filter_upwards [hp] with n hn
    rw [hn]
    exact hA n
  have h₀ : MeasurePreserving Z ρ (P ∞).toMeasure := hq.symm ▸ hZ
  have he := hP.centered (hP.root_tame T M (w := fun _ => w) fun _ _ _ _ _ => continuous_const)
  refine (square_limit hP he (fun n => (hA n).measurable) hm h₀ ha).congr' ?_
  filter_upwards [hp] with n hn
  rw [hn,hq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage
end
