module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Scale

/-! Number the auxiliary site first. Its zero direction keeps all pair
products strictly positive away from the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {k : Fin n} {D : Finset (Fin n)} {p q : Fin n → Space}
  {f : Fin n → Fin N → ℝ} {g : Fin N → ℝ} {u : Space} {a : Fin 3}

def prepend {α : Type} (u : α) (p : Fin n → α) : Fin (n+1) → α := Fin.cons u p

def later (D : Finset (Fin n)) := D.map (Fin.succEmb n)

theorem later_mem (D : Finset (Fin n)) (k : Fin n) : k.succ ∈ later D ↔ k ∈ D := by
  simp [later]

theorem later_zero (D : Finset (Fin n)) : 0 ∉ later D := by
  simp [later]

theorem later_all : later (Finset.univ : Finset (Fin n)) = Circle.others (0 : Fin (n+1)) := by
  ext l
  refine Fin.cases ?_ (fun k => ?_) l
  · simp [later_zero,Circle.others]
  · simp [later_mem,Circle.others]

theorem atPoints_later (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (p : Fin n → Space) (D : Finset (Fin n)) (u : Space) :
    atPoints i j ν R (prepend 0 f) (prepend u p) (Circle.others 0) (later D) =
      atPoints i j ν R f p Finset.univ D := by
  have he : Circle.others 0 \ later D = later (Finset.univ \ D) := by
    ext l
    refine Fin.cases ?_ (fun k => ?_) l
    · simp [Circle.others,later_zero]
    · simp [Circle.others,later_mem]
  rw [atPoints,Circle.word,he,← later_all]
  simp only [atPoints,Circle.word,Circle.read,later,Finset.prod_map,show ∀ l : Fin n, Fin.succEmb n l = l.succ from fun _ => rfl,
    prepend,corners,Fin.cons_succ,Finset.card_map]

theorem prepend_unit (hf : ∀ l, ∑ c ∈ Finset.univ.erase i, f l c ^ 2 = 1) :
    ∀ l, l ≠ 0 → ∑ c ∈ Finset.univ.erase i, prepend 0 f l c ^ 2 = 1 := by
  intro l
  exact Fin.cases (by simp) (fun k _ => by simpa only [prepend,Fin.cons_succ] using hf k) l

theorem prepend_pos (hpos : ∀ l m, l ≠ m → 0 < skew i (f l) (f m)) :
    ∀ l m, l ≠ m → 0 < skew i (prepend 0 f l) (prepend 0 f m) := by
  intro l m
  refine Fin.cases ?_ (fun r => ?_) l
  · exact Fin.cases (by simp) (fun k => by simp [prepend,skew]) m
  · refine Fin.cases (by simp [prepend,skew]) (fun k h => ?_) m
    simpa only [prepend,Fin.cons_succ] using hpos r k (fun e => h (congrArg Fin.succ e))

theorem prepend_extra (h : ∀ l, 1 ≤ skew i g (f l)) : ∀ l, 1 ≤ skew i g (prepend 0 f l) := by
  intro l
  exact Fin.cases (by simp [prepend,skew]) (fun k => by simpa only [prepend,Fin.cons_succ] using h k) l

theorem Fixed.prepend (h : Fixed k p q) (u : Space) :
    Fixed k.succ (Mixed.prepend u p) (Mixed.prepend u q) := by
  intro l
  refine Fin.cases (fun _ => rfl) (fun m hm => ?_) l
  simpa only [Mixed.prepend,Fin.cons_succ] using h m (fun e => hm (congrArg Fin.succ e))

theorem prepend_shadow (h : ∀ l m, l ≠ m → p l a ≠ p m a) (hu : ∀ l, u a ≠ p l a) :
    ∀ l m, l ≠ m → prepend u p l a ≠ prepend u p m a := by
  intro l m
  refine Fin.cases ?_ (fun r => ?_) l
  · exact Fin.cases (by simp)
      (fun k _ => by simpa only [prepend,Fin.cons_succ,Fin.cons_zero] using hu k) m
  · refine Fin.cases (fun _ => by simpa only [prepend,Fin.cons_succ,Fin.cons_zero] using (hu r).symm)
      (fun k hl => ?_) m
    simpa only [prepend,Fin.cons_succ] using h r k (fun e => hl (congrArg Fin.succ e))

theorem prepend_source (k : Fin n) (u : Space) (p : Fin n → Space) :
    sourceSum (prepend u p) k.succ = ‖p k - u‖⁻¹ + sourceSum p k := by
  rw [sourceSum,Fin.sum_univ_succ]
  simp [prepend,sourceSum]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
