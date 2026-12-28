module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Diagram
import Mathlib.Tactic.FinCases

/-! A colour label is constant along a used edge. Each prescribed
pair has its own label in its colour. This property survives a move
along an edge, and it rules out every incorrect partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset

variable {I V : Type}

/-- A marked slot has a prescribed real colour. An unmarked one is
an interaction edge and may have either colour. -/
def paint (m : Bool) (r : I → Option (Fin 2)) (f : I → Fin 2) (i : I) : Fin 2 :=
  match r i with
  | none => f i
  | some c => if m then 0 else c

def Valid (r : I → Option (Fin 2)) (p q : I → V) (f : I → Fin 2) (s : Finset I) : Prop :=
  ∃ g : Fin 2 → V → Option I, ∀ i ∈ s,
    g (f i) (p i) = g (f i) (q i) ∧ (r i ≠ none → g (f i) (p i) = some i)

variable {r : I → Option (Fin 2)} {p q : I → V} {f f' : I → Fin 2}
  {i j : I} {s t : Finset I}

theorem Valid.congr (h : Valid r p q f s) (he : ∀ i ∈ s, f i = f' i) :
    Valid r p q f' s := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun i hi => by rw [← he i hi]; exact hg i hi⟩

theorem Valid.mono (h : Valid r p q f s) (hst : t ⊆ s) : Valid r p q f t := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun i hi => hg i (hst hi)⟩

variable [DecidableEq I]

theorem Valid.receive (h : Valid r p q f s) (hi : i ∈ s) (hr : r i ≠ none)
    (hj : j ∈ s.erase i) (hc : f j = f i) (x : V)
    (hx : (p j = p i ∧ x = q j) ∨ (q j = p i ∧ x = p j)) :
    r j = none ∧ Valid r (Function.update p i x) q f (s.erase j) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨hne, hjs⟩ := mem_erase.mp hj
  have hv := hg j hjs
  rw [hc] at hv
  have ha : g (f i) (p j) = g (f i) (p i) := by
    rcases hx with ⟨h₁,_⟩ | ⟨h₁,_⟩
    · rw [h₁]
    exact hv.1.trans (congrArg _ h₁)
  constructor
  · by_contra hnr
    exact hne (Option.some.inj ((hv.2 hnr).symm.trans (ha.trans ((hg i hi).2 hr))))
  · refine ⟨g, fun k hk => ?_⟩
    by_cases he : k = i
    · subst k
      have hp : g (f i) x = g (f i) (p i) := by
        rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact hv.1.symm.trans ha
        exact ha
      rw [Function.update_self, hp]
      exact hg i hi
    rw [Function.update_of_ne he]
    exact hg k (mem_of_mem_erase hk)

variable [Fintype V]

open Classical in
def term (m : Bool) (r : I → Option (Fin 2)) (p q : I → V)
    (s : Finset I) (f : I → Fin 2) :=
  let d := paint m r f
  if m = true ∨ Valid r p q d s then read m p q d s else 0

omit [DecidableEq I] in
theorem term_congr (m : Bool) (r : I → Option (Fin 2)) (p q : I → V)
    (he : ∀ i ∈ s, f i = f' i) : term m r p q s f = term m r p q s f' := by
  classical
  have hd (i : I) (hi : i ∈ s) : paint m r f i = paint m r f' i := by
    simp only [paint, he i hi]
  have hv : Valid r p q (paint m r f) s ↔ Valid r p q (paint m r f') s :=
    ⟨fun h => h.congr hd, fun h => h.congr fun i hi => (hd i hi).symm⟩
  have hu : diagram m p q (paint m r f) s = diagram m p q (paint m r f') s :=
    prod_congr rfl fun i hi => by rw [hd i hi]
  simp only [term, read, hu]
  exact if_congr (or_congr_right hv) rfl rfl

theorem term_nonneg [DecidableEq V] (m : Bool) (r : I → Option (Fin 2))
    (p q : I → V) (s : Finset I) (f : I → Fin 2) : 0 ≤ term m r p q s f := by
  classical
  unfold term
  exact ite_nonneg (read_nonneg _ _ _ _ _) le_rfl

omit [DecidableEq I] in
@[simp] theorem term_true (r : I → Option (Fin 2)) (p q : I → V)
    (s : Finset I) (f : I → Fin 2) :
    term true r p q s f = read true p q (paint true r f) s := by
  simp [term]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
