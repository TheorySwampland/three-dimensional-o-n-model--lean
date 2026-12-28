module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Mask
import Mathlib.Tactic.Linarith

/-! Every compact magnetic reading is measurable, up to a null set, on
joining the observations of an open set and its open exterior whenever
the separating boundary has zero volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {U : Set (Point 2)}

open Strong.Magnetic (info)

theorem approximate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ho : IsOpen U) (hf : volume (frontier U) = 0)
    (f : SpinTest 2) (hc : HasCompactSupport ⇑f) :
    ∃ Z : ℕ → Field 2 → ℝ,
      (∀ n, Measurable[info U ⊔ info (closure U)ᶜ] (Z n)) ∧
      (∀ n, Integrable (fun ω : Field 2 => (ω f - Z n ω)^2) μ.toMeasure) ∧
      Tendsto (fun n => ∫ ω : Field 2, (ω f - Z n ω)^2 ∂μ.toMeasure) atTop (𝓝 0) := by
  obtain ⟨g,hg,hg'⟩ := Mask.exhaust ho f
  obtain ⟨q,hq,hq'⟩ := Mask.exhaust (U := (closure U)ᶜ) isClosed_closure.isOpen_compl f
  let E := fun n => f - (g n + q n)
  have hb (n x) : ‖E n x‖ ≤ 3 * ‖f x‖ := by
    change ‖f x - (g n x + q n x)‖ ≤ _
    exact (norm_sub_le ..).trans (by
      linarith only [norm_add_le (g n x) (q n x),(hg n).2.2 x,(hq n).2.2 x])
  have he : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop, E n x = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hf] with x hx
    by_cases hu : x ∈ U
    · filter_upwards [hg' x hu] with n hn
      have hz : q n x = 0 := by
        by_contra h'
        exact (hq n).2.1 (subset_tsupport _ h') (subset_closure hu)
      change f x - (g n x + q n x) = 0
      rw [hn,hz,add_zero,sub_self]
    have ht : x ∈ (closure U)ᶜ :=
      fun hm => hx ⟨hm,fun hi => hu (interior_subset hi)⟩
    filter_upwards [hq' x ht] with n hn
    have hz : g n x = 0 := by
      by_contra h'
      exact hu ((hg n).2.1 (subset_tsupport _ h'))
    change f x - (g n x + q n x) = 0
    rw [hn,hz,zero_add,sub_self]
  refine ⟨fun n ω => ω (g n) + ω (q n),?_,?_⟩
  · intro n
    exact ((Strong.Magnetic.evaluate (hg n).1 (hg n).2.1).mono le_sup_left le_rfl).add
      ((Strong.Magnetic.evaluate (hq n).1 (hq n).2.1).mono le_sup_right le_rfl)
  simpa only [E,map_sub,map_add] using residual hν hS ha h hμ hc hb he

theorem evaluate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ho : IsOpen U) (hf : volume (frontier U) = 0)
    (f : SpinTest 2) (hc : HasCompactSupport ⇑f) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧
      (fun ω : Field 2 => ω f) =ᵐ[μ.toMeasure] Y :=
  Limit.reading hc (approximate hν hS ha h hμ ho hf f hc)

theorem cylinder (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ho : IsOpen U) (hf : volume (frontier U) = 0)
    {X : Field 2 → ℝ} (hX : Strong.Exterior.Cylinder Set.univ X) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧ X =ᵐ[μ.toMeasure] Y :=
  Limit.cylinder (approximate hν hS ha h hμ ho hf) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary
end
