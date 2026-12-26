module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Rule

/-! Pass between the ordered row and a subset of the labels. Numbering is
immaterial to the mean, and the remaining copy of a tensor sits at its original point. -/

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
  {m n R : ℕ} {f : Fin n → Fin N → ℝ} {s D : Finset (Fin n)} {k : Fin n}

def flags (e : Fin m ≃ ↥s) (D : Finset (Fin n)) (l : Fin m) := decide ((e l).val ∈ D)

def number {α : Type} (e : Fin m ≃ ↥s) (v : Fin n → α) (l : Fin m) := v (e l).val

theorem flags_good (e : Fin m ≃ ↥s) (hf : Admissible i f D) :
    Admissible i (number e f) (doubles (flags e D)) := by
  refine ⟨fun k => hf.1 _,fun k hk => hf.2 _ ?_⟩
  simpa [doubles,flags] using hk

theorem flags_card (e : Fin m ≃ ↥s) (hD : D ⊆ s) : (doubles (flags e D)).card = D.card := by
  have h1 : D.card = ∑ k ∈ s, if k ∈ D then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hD]
    simp
  rw [h1,Finset.sum_subtype s (p := fun k => k ∈ s) (fun k => Iff.rfl),
    show (doubles (flags e D)).card = ∑ k, if (e k).val ∈ D then (1:ℕ) else 0 from by
      simp [doubles,flags,Finset.sum_boole]]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem labels_erase (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (D : Finset (Fin n)) (hk : k ∈ s) :
    (labels f x s D).Perm (⟨decide (k ∈ D),f k,x k⟩ :: labels f x (s.erase k) D) := by
  have h1 : s.toList.Perm (k :: (s.erase k).toList) := by
    simpa only [Finset.insert_erase hk] using Finset.toList_insert (Finset.notMem_erase k s)
  exact h1.map _

theorem labels_drop (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (D : Finset (Fin n)) (hk : k ∉ s) :
    labels f x s (D.erase k) = labels f x s D := by
  refine List.map_congr_left fun l hl => ?_
  have h : l ≠ k := fun e => hk (e ▸ Finset.mem_toList.mp hl)
  simp [h]

theorem number_perm (e : Fin m ≃ ↥s) (f : Fin n → Fin N → ℝ) (p : Fin n → Space)
    (D : Finset (Fin n)) (R : ℕ) :
    (position (flags e D) (number e f) (number e p) R).Perm
      (labels f (fun l => corner R (p l)) s D) := by
  rw [position,row,List.ofFn_eq_map]
  have h1 := (enumerate_perm s e).map fun k => Label.mk (decide (k ∈ D)) (f k) (corner R (p k))
  rw [List.map_map] at h1
  exact h1

theorem number_tail (e : Fin m ≃ ↥s) (f : Fin n → Fin N → ℝ) (p : Fin n → Space)
    (D : Finset (Fin n)) (R : ℕ) (l : Fin m) :
    (tailRow (flags e D) (number e f) (number e p) l R).Perm
      (labels f (fun k => corner R (p k)) (s.erase (e l).val) D) := by
  have h1 := (enumerate_erase_perm s e l).map fun k => Label.mk (decide (k ∈ D)) (f k) (corner R (p k))
  rw [List.map_map] at h1
  exact h1

theorem return_one (e : Fin m ≃ ↥s) (f : Fin n → Fin N → ℝ) (p : Fin n → Space)
    (D : Finset (Fin n)) (l : Fin m) :
    mean i j ν R (relic (flags e D l) (number e f l) (corner R (number e p l)) ++
      tailRow (flags e D) (number e f) (number e p) l R) =
    if (e l).val ∈ D then mean i j ν R (labels f (fun k => corner R (p k)) s (D.erase (e l).val))
    else mean i j ν R (labels f (fun k => corner R (p k)) (s.erase (e l).val) D) := by
  have h1 := number_tail e f p D R l
  by_cases hl : (e l).val ∈ D
  · rw [ite_eq_left hl,mean_perm (labels_erase _ _ _ (e l).property),labels_drop _ _ D (Finset.notMem_erase _ _)]
    simp only [relic,flags,decide_eq_true hl,ite_true,List.cons_append,List.nil_append,
      Finset.notMem_erase,decide_false]
    exact mean_perm (h1.cons _)
  · simpa [relic,flags,hl] using (mean_perm (i := i) (j := j) (ν := ν) (R := R) h1)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
