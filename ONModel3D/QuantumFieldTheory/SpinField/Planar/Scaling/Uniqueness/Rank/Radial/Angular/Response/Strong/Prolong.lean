module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Prolong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Strong

/-! The quadratic error acquires the same constant volume factor
when both responses ignore the trailing coordinates. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open QFTInfra.Foundation
open scoped Topology


theorem Strong.prolong {n : ℕ} {D U : Set (Point 2)} {ι : Type*} {l : Filter ι}
    {F : ι → Config 2 n → ℝ} {f : Config 2 n → ℝ}
    (h : Strong l D U F f) (hD : IsCompact D) (m : ℕ) :
    Strong l D U (fun i => head m (F i)) (head m f) := by
  refine ⟨?_,head_mem hD h.mem m,h.eventual.mono fun _ hi => head_mem hD hi m,?_⟩
  · exact h.continuous.comp (continuous_pi fun i => continuous_apply (Fin.castAdd m i)).continuousOn
      (fun _ hz => ⟨hz.1.comp (Fin.castAdd_injective n m),fun i => hz.2 _⟩)
  have ht := h.limit.mul_const ((domain D m).real Set.univ)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [h.eventual] with i hi
  exact (head_cost hD (hi.sub h.mem) m).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
