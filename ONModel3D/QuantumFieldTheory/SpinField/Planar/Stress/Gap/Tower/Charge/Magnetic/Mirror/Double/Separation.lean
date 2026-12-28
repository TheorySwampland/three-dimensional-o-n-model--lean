module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Double.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Limit.Pair

/-! # Separation for two simultaneous openings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror.Double

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial (Index)
open Multiple (cons_distinct)
open Filter
open scoped Topology

variable {k m : ℕ} {x y : Point 2} {u : Config 2 k} {v : Config 2 m}

theorem centers (hi : Function.Injective (Fin.cons x (Fin.cons y (Fin.append u v)))) :
    Function.Injective (Fin.append (Fin.cons x (Fin.cons y u)) v) := by
  obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
  apply cons_distinct
  refine Fin.cons_injective_iff.mpr ⟨?_,cons_distinct hy⟩
  rintro ⟨i,he⟩
  apply hx
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left] at he
    cases i using Fin.cases with
    | zero => exact ⟨0,he⟩
    | succ i => exact ⟨(Fin.castAdd m i).succ, by
        simpa only [Fin.cons_succ,Fin.append_left] using he⟩
  | right j =>
    rw [Fin.append_right] at he
    exact ⟨(Fin.natAdd k j).succ,by rw [Fin.cons_succ,Fin.append_right]; exact he⟩

/-- The centers of all spectator tensors stay fixed. The four new magnetic
legs can approach each other at the same rate. -/
theorem opened (hi : Function.Injective (Fin.append (Fin.cons x (Fin.cons y u)) v)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : Index,
      Function.Injective (Fin.append u (slot y t j (slot x t i v))) := by
  obtain ⟨a,ha,_,hs⟩ := Multiple.compact_spaced
    (L := {Fin.append (Fin.cons x (Fin.cons y u)) v})
    isCompact_singleton (by simpa using hi)
  have hd := Multiple.append_data ha (hs _ rfl)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by positivity : 0 < 2*a))] with t ht ht' i j
  have he := hd.shrink (lt_min ha ht) (min_le_left _ _)
  have h₁ := he.step (min_le_right _ _) ht'.le i
  have h₂ := h₁.step (min_le_right _ _) ht'.le j
  simpa only [slot,Fin.tail_cons,Fin.cons_zero] using Multiple.spacing_injective h₂

/-- The magnetic tuple remains off all diagonals for every pair of face
directions and colors, including the case of an empty spectator word. -/
theorem distinct (hi : Function.Injective (Fin.cons x (Fin.cons y v))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : Index, Function.Injective (slot x t i (slot y t j v)) := by
  simp only [Fin.cons_injective_iff,Fin.range_cons,Set.mem_insert_iff,not_or] at hi
  obtain ⟨⟨hxy,hx⟩,hy,hv⟩ := hi
  have he : Function.Injective (Fin.append ![y,x] v) := by
    refine Fin.append_injective_iff.mpr ⟨?_,hv,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hxy h.symm).elim
      · exact (hxy h).elim
      · rfl
    · intro i j
      fin_cases i
      · exact fun h => hy ⟨j,h.symm⟩
      · exact fun h => hx ⟨j,h.symm⟩
  filter_upwards [opened (x := y) (y := x) (u := ![]) (v := v) he] with t ht i j
  exact (Fin.append_injective_iff.mp (ht j i)).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror.Double
end
