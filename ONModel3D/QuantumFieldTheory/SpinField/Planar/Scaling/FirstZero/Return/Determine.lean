module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Determine.Filter
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The joint Hermite coordinates distinguish laws. A countably
generated filter retaining their basic open sets determines a single
subsequential limit. Applying the subsequence criterion there gives
both weak convergence and convergence of every mixed moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

open Filter TopologicalSpace MeasureTheory
open scoped Topology

variable {X : ℕ → FieldLaw 2} {K : Set (FieldLaw 2)}

private theorem determine_by {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    {π : FieldLaw 2 → Y} (hp : Continuous π) (hinj : Function.Injective π)
    (hi : ∀ n, Collision.HasProducts (X n))
    (hx : ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw 2), StrictMono k ∧ μ ∈ K ∧
        HasFieldLimit atTop (fun j => X (a (k j))) μ)
    (U : Tail) : ∃ μ ∈ K, HasFieldLimit (U.val : Filter ℕ) X μ := by
  obtain ⟨L,hL,hU,ht,he⟩ := tail_filter (π ∘ X) U
  have : L.NeBot := neBot_of_le hU
  obtain ⟨a,ha⟩ := L.exists_seq_tendsto
  obtain ⟨k,μ,hk,hμ,hl⟩ := hx a (ha.mono_right ht)
  have hπ : Tendsto (π ∘ X) L (𝓝 (π μ)) :=
    he (a ∘ k) _ (ha.comp hk.tendsto_atTop) ((hp.tendsto μ).comp hl.1)
  have hsub (b : ℕ → ℕ) (hb : Tendsto b atTop L) :
      ∃ r : ℕ → ℕ, HasFieldLimit atTop (fun j => X (b (r j))) μ := by
    obtain ⟨r,ν,hr,_,hv⟩ := hx b (hb.mono_right ht)
    have heq : ν = μ := hinj (tendsto_nhds_unique ((hp.tendsto ν).comp hv.1)
      (hπ.comp (hb.comp hr.tendsto_atTop)))
    exact ⟨r,heq ▸ hv⟩
  refine ⟨μ,hμ, Tendsto.mono_left (tendsto_of_subseq_tendsto ?_) hU, fun n f =>
    ⟨(hl.2 n f).1, fun j => hi j n f, Tendsto.mono_left (tendsto_of_subseq_tendsto ?_) hU⟩⟩
  · intro b hb
    obtain ⟨r,hr⟩ := hsub b hb
    exact ⟨r,hr.1⟩
  · intro b hb
    obtain ⟨r,hr⟩ := hsub b hb
    exact ⟨r,(hr.2 n f).2.2⟩

theorem determine (hi : ∀ n, Collision.HasProducts (X n))
    (hx : ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw 2), StrictMono k ∧ μ ∈ K ∧
        HasFieldLimit atTop (fun j => X (a (k j))) μ)
    (U : Tail) : ∃ μ ∈ K, HasFieldLimit (U.val : Filter ℕ) X μ := by
  refine determine_by (ProbabilityMeasure.continuous_map
    (OrderedPhase.continuous_fieldCoordinates (N := 2))) ?_ hi hx U
  exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return
