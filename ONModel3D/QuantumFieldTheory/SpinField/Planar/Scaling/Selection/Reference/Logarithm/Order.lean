module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Ratio
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! A branch of the pressure obtained by inserting the objects in a
fixed order. Only the ratio at one insertion is passed to the principal
logarithm. The total partition can wind far from the positive ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm

open Finset
open scoped Classical

variable {I : Type*} {G : Gas I} {a : I → ℂ} {s : Finset I} {rank : I → ℕ} {w : I → ℝ}

def before (rank : I → ℕ) (s : Finset I) (i : I) :=
  s.filter fun j => rank j < rank i

def ratio (G : Gas I) (rank : I → ℕ) (a : I → ℂ) (s : Finset I) (i : I) :=
  G.partition a (insert i (before rank s i)) / G.partition a (before rank s i)

def value (G : Gas I) (rank : I → ℕ) (a : I → ℂ) (s : Finset I) :=
  ∑ i ∈ s, Complex.log (ratio G rank a s i)

/-- No order on the full index type is needed. -/
theorem enumerate (s : Finset I) : ∃ rank : I → ℕ, Set.InjOn rank ↑s := by
  let e := Fintype.equivFin s
  let f (i : I) := if h : i ∈ s then (e ⟨i,h⟩).val else 0
  refine ⟨f,fun i hi j hj he => ?_⟩
  change i ∈ s at hi
  change j ∈ s at hj
  have hm : e ⟨i,hi⟩ = e ⟨j,hj⟩ := Fin.ext (by simpa only [f,dite_eq_left hi,dite_eq_left hj] using he)
  exact congrArg Subtype.val (e.injective hm)

theorem step {i : I} (hi : i ∉ s) (hl : ∀ j ∈ s, rank j < rank i) :
    value G rank a (insert i s) = Complex.log (G.partition a (insert i s) / G.partition a s)
      + value G rank a s := by
  have he : before rank (insert i s) i = s := by
    ext j
    rw [before,mem_filter,mem_insert]
    exact ⟨fun h => h.1.resolve_left (fun h' => (ne_of_lt h.2) (congrArg rank h')),
      fun hj => ⟨.inr hj,hl _ hj⟩⟩
  rw [value, sum_insert hi, ratio, he, value]
  apply congrArg (Complex.log (G.partition a (insert i s) / G.partition a s) + ·)
  refine sum_congr rfl fun j hj => ?_
  have hj' : before rank (insert i s) j = before rank s j := by
    simp [before,filter_insert,not_lt.mpr (hl j hj).le]
  rw [ratio, ratio, hj']

theorem exponential (hr : Set.InjOn rank ↑s) (h : G.Small a w s) :
    Complex.exp (value G rank a s) = G.partition a s := by
  induction s using Finset.induction_on_max_value rank with
  | empty => simp [value,G.empty]
  | insert i s hi hl ih =>
    have hs := h.restrict (subset_insert i s)
    have hj := hr.mono (show (s : Set I) ⊆ ↑(insert i s) from subset_insert _ _)
    have hu (j) (hx : j ∈ s) : rank j < rank i :=
      lt_of_le_of_ne (hl j hx) fun he => hi ((hr (mem_insert_of_mem hx) (mem_insert_self _ _) he) ▸ hx)
    rw [step hi hu,Complex.exp_add,ih hj hs,
      Complex.exp_log (div_ne_zero h.nonzero hs.nonzero),div_mul_cancel₀ _ hs.nonzero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm
