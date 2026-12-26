module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Count
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Invariant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Recurrence

/-! Keep the same family, both for choosing the centre and for
testing returns. The law of the shift may depend on the family but
the positive lower bound on its mass is independent of orbit length. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open Filter MeasureTheory Scaling.FirstZero
open Scaling.FirstZero.Return (Tail shift)
open scoped Topology

structure Visits (E : Set ℕ) (q : Orbit.Cycle) : Prop where
  centre : E ∈ q.main.val
  inward : ∀ᶠ n in (q.inward.val : Filter ℕ), E ∈ (q.down n).val
  outward : ∀ᶠ n in (q.outward.val : Filter ℕ), E ∈ (q.up n).val

structure Reads (q : Orbit.Cycle) (g : Tail → ℝ) : Prop where
  inward : Tendsto (fun n => g (q.down n)) (q.inward.val : Filter ℕ) (𝓝 (g q.main))
  outward : Tendsto (fun n => g (q.up n)) (q.outward.val : Filter ℕ) (𝓝 (g q.main))

theorem selection {ι : Type} [Countable ι] [Nonempty ι] {E : Set ℕ} (hd : Dense E)
    (B : ι → Tail → ℝ) (hb : ∀ k, @Measurable Tail ℝ (borel Tail) _ (B k)) :
    ∃ q, Visits E q ∧ ∀ k, Reads q (B k) := by
  let : MeasurableSpace Tail := borel Tail
  have : BorelSpace Tail := ⟨rfl⟩
  obtain ⟨γ,hγ,h⟩ := blocks hd
  obtain ⟨μ,hμ,ht,hg⟩ := invariant (g := flag E) shift.continuous (fun n => average (h n))
  have hs : MeasurableSet (sectionOf E) := (section_clopen E).isOpen.measurableSet
  have hp : μ (sectionOf E) ≠ 0 := by
    intro he
    simp only [flag_apply,integral_indicator hs,setIntegral_measure_zero _ he] at hg
    exact hγ.not_ge hg
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  obtain ⟨x,U,V,hx,hu,hv,hU,hV⟩ := recurrence (T := shift) ht hs hp (B ∘ f) (fun k => hb _)
  refine ⟨⟨x,V,U⟩,⟨hx,hv,hu⟩,?_⟩
  intro i
  obtain ⟨k,rfl⟩ := hf i
  exact ⟨hV k,hU k⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
