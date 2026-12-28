module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Mono

/-! The charge first assigned in a step is the set difference
between the selections at the two adjacent strict prefixes. This
bookkeeping is independent of all radii and holding times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal Classical

namespace Stop

variable {I α : Type} (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)

def born (u : List I) (y : I) : Finset α :=
  Choose.picked Z f A Q (u ++ [y]) \ Choose.picked Z f A Q u

theorem born_sub (u : List I) (y : I) : born Z f A Q u y ⊆ Z := by
  intro z hz
  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1

theorem born_at {z : α} (hz : z ∈ Z) {b : I} (p : Cut (A z) (· ≠ b))
    (hp : Choose.total Z f A p.val.1 < Q) : z ∈ born Z f A Q p.val.1 p.val.2 := by
  let p' : Entry (A z) := ⟨p.val,p.property.1,p.property.2.1,fun _ _ => trivial⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hz,p',[],rfl,hp⟩,?_⟩
  intro he
  have hm := Choose.picked_seen Q he
  obtain ⟨_,i,hi,h'⟩ := Finset.mem_filter.mp hm
  exact p.property.2.1 i hi h'

def value (Φ : α → (I → ℝ) → ℝ≥0∞) (r : I → ℝ) : ℝ≥0∞ :=
  ∑ z ∈ Z, ENNReal.ofReal (f z) * Φ z r

variable {Φ : α → (I → ℝ) → ℝ≥0∞}

theorem measurable_value (h : ∀ z, Measurable (Φ z)) : Measurable (value Z f Φ) :=
  Finset.measurable_sum _ fun z _ => (h z).const_mul _

theorem value_anti (h : ∀ z, Antitone (Φ z)) : Antitone (value Z f Φ) :=
  fun _ _ he => Finset.sum_le_sum fun z _ => mul_le_mul_right (h z he) _

theorem value_union (Φ : α → (I → ℝ) → ℝ≥0∞) (u : List I) (j : I) :
    value (Choose.picked Z f A Q (u ++ [j])) f Φ =
      fun r => value (Choose.picked Z f A Q u) f Φ r + value (born Z f A Q u j) f Φ r := by
  classical
  have h : Choose.picked Z f A Q u ⊆ Choose.picked Z f A Q (u ++ [j]) :=
    Choose.eligible_mono (List.prefix_append _ _)
  funext r
  rw [value,value,value,born,add_comm,Finset.sum_sdiff h]

def due (U : α → I → (I → ℝ) → ℝ≥0∞) (u : List I) (j : I) (r : I → ℝ) :=
  ∑ z ∈ born Z f A Q u j, ENNReal.ofReal (f z) * U z j r

theorem measurable_due {U : α → I → (I → ℝ) → ℝ≥0∞}
    (h : ∀ z j, Measurable (U z j)) (u : List I) (j : I) :
    Measurable (due Z f A Q U u j) := Finset.measurable_sum _ fun z _ => (h z j).const_mul _

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
