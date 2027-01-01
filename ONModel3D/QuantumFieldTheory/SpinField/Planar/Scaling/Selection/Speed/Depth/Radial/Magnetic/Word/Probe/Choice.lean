module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log

/-! Choose the most demanding threshold violated at a time. This allows the rate to be selected after restricting the filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset Filter Real
open scoped Topology Classical

variable {l L : Filter ℕ} {T j : ℕ → ℕ}

variable (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → Prop)

def fails (s d : ℕ) := ∃ i ∈ Icc d (T s), ¬ P d s i

def worst (s : ℕ) := Nat.findGreatest (fails T P s) (T s)

theorem worst_ge {s d : ℕ} (h : fails T P s d) : d ≤ worst T P s := by
  have hl : d ≤ T s := by
    obtain ⟨j,hj,_⟩ := h
    exact (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2
  exact Nat.le_findGreatest hl h

theorem worst_bad {s : ℕ} (h : 1 ≤ worst T P s) : fails T P s (worst T P s) :=
  Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt h)

theorem choose : ∃ j : ℕ → ℕ, ∀ s, 1 ≤ worst T P s →
    worst T P s ≤ j s ∧ j s ≤ T s ∧ ¬ P (worst T P s) s (j s) := by
  refine Classical.axiomOfChoice (r := fun s i : ℕ => 1 ≤ worst T P s →
    worst T P s ≤ i ∧ i ≤ T s ∧ ¬ P (worst T P s) s i) ?_
  intro s
  by_cases h : 1 ≤ worst T P s
  · obtain ⟨i,hi,hb⟩ := worst_bad T P h
    exact ⟨i,fun _ => ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,hb⟩⟩
  exact ⟨0,fun hh => False.elim (h hh)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
