module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Frozen

/-! # Change of units in the two-word determinant

The determinant involves a fixed finite set of mixed moments and is
homogeneous of total degree equal to the sum of the two word lengths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Selection Filter MeasureTheory
open FirstZero.Ball (RealWord)
open ConformalFieldTheory.Lattice (insert tendsto_insert)
open scoped Topology

theorem determinant_tendsto {X : ℕ → FieldLaw 2} {μ : FieldLaw 2}
    (hl : HasFieldLimit atTop X μ) (i j : Separate.Test) :
    Tendsto (fun k => determinant (X k) i j) atTop (𝓝 (determinant μ i j)) :=
  ((tendsto_insert hl i.l i.f (Trace.Motion.special.transport ∘ i.f)).mul
    (tendsto_insert hl j.l j.f (Trace.Motion.dilation.mark ∘ j.f))).sub
    ((tendsto_insert hl j.l j.f (Trace.Motion.dilation.transport ∘ j.f)).mul
      (tendsto_insert hl i.l i.f (Trace.Motion.special.mark ∘ i.f)))

theorem determinant_map (μ : FieldLaw 2) (c : ℝ) (i j : Separate.Test) :
    determinant (μ.map (fun ω => c • ω)) i j = c^(i.n+j.n) * determinant μ i j := by
  have he {n : ℕ} (l : Fin n → Fin 2) (f g : Fin n → RealTest) :
      insert (μ.map (fun ω => c • ω)) l f g = c ^ n * insert μ l f g := by
    unfold ConformalFieldTheory.Lattice.insert
    simp only [RealWord,mixedMoment_map_smul,Finset.mul_sum]
  simp only [determinant,transport,contact,he,pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
