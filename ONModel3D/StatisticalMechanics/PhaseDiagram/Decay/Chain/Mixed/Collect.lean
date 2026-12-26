module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Line

/-! Collect the scalar contractions in a row. Only a single separating
coordinate is needed and the number of tensor labels is arbitrary. -/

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
  {n R L : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ}
  {u : Space} {p : Fin n → Space} {a : Fin 3} {ε : ℝ}

def tailRow (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (p : Fin n → Space)
    (k : Fin n) (R : ℕ) : List (Label N) :=
  ((List.finRange n).erase k).map fun l => ⟨b l,g l,corner R (p l)⟩

theorem tailRow_perm (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (p : Fin n → Space)
    (k : Fin n) (R : ℕ) :
    (position b g p R).Perm (⟨b k,g k,corner R (p k)⟩ :: tailRow b g p k R) := by
  rw [position,row,List.ofFn_eq_map]
  exact (List.perm_cons_erase (List.mem_finRange k)).map _

theorem tailRow_outside (hg : Admissible i g (doubles b)) (hε : 0 < ε)
    (ha : ∀ k l, k ≠ l → 8 * ε < |p k a - p l a|) (k : Fin n) :
    Outside i (p k) a ε (tailRow b g p k) := by
  have hin : Function.Injective p := by
    intro l m h
    by_contra hlm
    have := ha l m hlm
    rw [h,sub_self,abs_zero] at this
    linarith
  obtain ⟨κ,Λ,m,hκ,h1⟩ := position_table hg hin
  refine ⟨κ,Λ,m,hκ,?_⟩
  filter_upwards [h1,half_small hε] with R h2 hR
  have h3 := tailRow_perm b g p k R
  refine ⟨by have := h3.length_eq; simp only [List.length_cons] at this; omega,
    (h2.2.1.perm h3).sublist (List.sublist_cons_self _ _),fun d hd => ?_⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hd
  have h4 := ha l k (((List.nodup_finRange n).mem_erase_iff.mp hl).1)
  have h5 : (0:ℝ) < R := by exact_mod_cast hR.1
  have h6 := abs_sub_le (p l a * R) (corner R (p l) a : ℝ) (p k a * R)
  rw [← sub_mul,abs_mul,Nat.abs_cast,abs_sub_comm (p l a * R)] at h6
  have h7 : (2:ℝ) ≤ ε / 2 * R := (div_le_iff₀ h5).mp hR.2
  change 4 * ε * R ≤ |(corner R (p l) a : ℝ) - p k a * R|
  linarith [mul_lt_mul_of_pos_right h4 h5,corner_coord hR.1 (p l) a]

theorem probe_perm {V W : List (Label N)} (h : V.Perm W) (w : Site →₀ ℝ) :
    probe i j ν R f V w = probe i j ν R f W w := by
  rw [probe_sum,probe_sum]
  exact Finset.sum_congr rfl fun x _ => congrArg (w x * ·) (mean_perm (h.cons _))

/-- The right hand side of the row contraction. -/
def collection (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin N → ℝ) (u : Space) (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (p : Fin n → Space) :=
  ∑ k, ‖u - p k‖⁻¹ * (multiplier i j ν R (b k) f (g k) *
    mean i j ν R (relic (b k) (g k) (corner R (p k)) ++ tailRow b g p k R))

theorem Context.collect (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hε : 0 < ε)
    (ha : ∀ k l, k ≠ l → 8 * ε < |p k a - p l a|) (hL : ∀ k, ‖p k‖ + 41 * ε < L)
    (u : Space) :
    Tendsto (fun R => (∑ k, ‖u - p k‖⁻¹ *
      test i j ν f (position b g p) L R (fun x => well ε (x - p k))) -
      collection i j ν R f u b g p) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun k _ =>
    (H.contract hf (g := g k) (b := b k) (fun h => hg.2 k (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩)) hε (hL k) (tailRow_outside hg hε ha k)).const_mul ‖u - p k‖⁻¹
  simp only [mul_zero,Finset.sum_const_zero] at ht
  refine ht.congr fun R => ?_
  rw [collection,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [defect,test_eq,probe_perm (tailRow_perm b g p k R),mul_sub]
    rfl


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
