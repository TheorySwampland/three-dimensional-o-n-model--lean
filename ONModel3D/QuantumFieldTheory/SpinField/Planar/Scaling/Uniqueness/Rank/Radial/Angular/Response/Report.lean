module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Tested

/-! Joint control of integrated scalar entries, including every finite
sum appearing in the real polarization of a replica pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology
namespace Response

variable {X : Type} [MeasurableSpace X] {ι : Type*} {l : Filter ι}
    {μ : Measure X} {F : ι → X → ℝ} {f w : X → ℝ}

structure Report (l : Filter ι) (μ : Measure X) (F : ι → X → ℝ) (f : X → ℝ) : Prop where
  integrable : Integrable f μ
  eventual : ∀ᶠ i in l, Integrable (F i) μ
  limit : Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ))

namespace Report

variable {G : ι → X → ℝ} {g : X → ℝ}

theorem add (h : Report l μ F f) (k : Report l μ G g) :
    Report l μ (fun i x => F i x + G i x) (fun x => f x + g x) := by
  refine ⟨h.integrable.add k.integrable,?_,?_⟩
  · exact (h.eventual.and k.eventual).mono fun _ t => t.1.add t.2
  rw [integral_add h.integrable k.integrable]
  refine (h.limit.add k.limit).congr' ?_
  filter_upwards [h.eventual,k.eventual] with i hi ki
  exact (integral_add hi ki).symm

theorem sub (h : Report l μ F f) (k : Report l μ G g) :
    Report l μ (fun i x => F i x - G i x) (fun x => f x - g x) := by
  refine ⟨h.integrable.sub k.integrable,?_,?_⟩
  · exact (h.eventual.and k.eventual).mono fun _ t => t.1.sub t.2
  rw [integral_sub h.integrable k.integrable]
  refine (h.limit.sub k.limit).congr' ?_
  filter_upwards [h.eventual,k.eventual] with i hi ki
  exact (integral_sub hi ki).symm

theorem mul (c : ℝ) (h : Report l μ F f) :
    Report l μ (fun i x => c * F i x) (fun x => c * f x) := by
  refine ⟨h.integrable.const_mul c,h.eventual.mono fun _ t => t.const_mul c,?_⟩
  simp only [integral_const_mul]
  exact h.limit.const_mul c

theorem congr (h : Report l μ F f) (hF : ∀ i x, F i x = G i x)
    (hf : ∀ x, f x = g x) : Report l μ G g := by
  rwa [← funext (fun i => funext (hF i)),← funext hf]

end Report

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
