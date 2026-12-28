module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Incidence
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Marginal

/-!
# Summing a matching over shared placements
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

open StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
  (edgeProd matchings mem_matchings pairSum_eq_matchings)
open NonGaussian.Pairing
open Finset
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric


variable {ι P V : Type} [Fintype ι] [LinearOrder ι] [Fintype P] [DecidableEq P]
    [Fintype V] [DecidableEq V]
    (e : ι ≃ P × Fin 2) (K : ι → ι → V → V → ℝ) {A d : ℝ} {σ : Equiv.Perm ι}

def cost (A d : ℝ) (i j : ι) := if arg e i = arg e j then A else d

def item (σ : Equiv.Perm ι) (k : ↥(starts σ)) (x : P → V) :=
  K k.val (σ k.val) (x (arg e k.val)) (x (arg e (σ k.val)))

omit [Fintype P] [Fintype V] [DecidableEq V] in
theorem uses (k : ↥(starts σ)) : Uses (feet e σ k) (item e K σ k) := by
  intro x y he
  exact congrArg₂ (K k.val (σ k.val)) (he _ (by simp [feet])) (he _ (by simp [feet]))

private theorem disjoint_cases (hσ : σ ∈ matchings univ) (k : ↥(starts σ)) :
    let L := feet e σ k
    let D := loops e hσ
    if arg e k.val = arg e (σ k.val) then
      D ∩ L = {arg e k.val} ∧ (univ \ D) ∩ L = ∅
    else D ∩ L = ∅ ∧ (univ \ D) ∩ L = L := by
  dsimp only
  split
  next h =>
    have hl := (loop_iff e hσ k.val).mpr h
    rw [feet, ← h, insert_eq_of_mem (mem_singleton_self _)]
    constructor <;> ext p <;> by_cases hp : p = arg e k.val <;> simp [hp,hl]
  next h =>
    have hl := (loop_iff e hσ k.val).not.mpr h
    have hr : arg e (σ k.val) ∉ loops e hσ := by
      rw [loop_iff, (mem_matchings.mp hσ).1]
      exact Ne.symm h
    have hn (p : P) (hp : p ∈ feet e σ k) : p ∉ loops e hσ := by
      rcases mem_insert.mp hp with hp|hp
      · exact hp.symm ▸ hl
      · exact (mem_singleton.mp hp).symm ▸ hr
    constructor
    · exact eq_empty_iff_forall_notMem.mpr fun p hp => hn p (mem_inter.mp hp).2 (mem_inter.mp hp).1
    · exact inter_eq_right.mpr fun p hp => mem_sdiff.mpr ⟨mem_univ _, hn p hp⟩

theorem item_bound (hσ : σ ∈ matchings univ) (hK : ∀ i j v w, 0 ≤ K i j v w)
    (ht : ∀ i j, i ≠ j → arg e i = arg e j → (∑ v, K i j v v) ≤ A)
    (hh : ∀ i j, (∑ v, ∑ w, K i j v w ^ 2) ≤ d^2) (hd : 0 ≤ d)
    (k : ↥(starts σ)) (x : P → V) :
    Real.sqrt (sumOver ((univ \ loops e hσ) ∩ feet e σ k)
      (fun y => sumOver (loops e hσ ∩ feet e σ k) (item e K σ k) y ^ 2) x) ≤
      cost e A d k.val (σ k.val) := by
  have h := disjoint_cases e hσ k
  unfold cost
  split
  next he =>
    rw [ite_eq_left he] at h
    rw [h.1, h.2, sumOver_empty, Real.sqrt_sq (sumOver_nonneg
      (D := {arg e k.val}) (f := item e K σ k) (fun _ => hK _ _ _ _) x)]
    rw [← Finset.insert_empty, sumOver_insert (notMem_empty _)]
    simpa only [sumOver_empty, item, ← he, Function.update_self] using
      ht k.val (σ k.val) (mem_filter.mp k.property).2.ne he
  next he =>
    rw [ite_eq_right he] at h
    rw [h.1, h.2, Real.sqrt_le_iff]
    refine ⟨hd, ?_⟩
    simp only [sumOver_empty, feet]
    rw [sumOver_insert (show arg e k.val ∉
      ({arg e (σ k.val)} : Finset P) by simpa using he)]
    simp_rw [← Finset.insert_empty, sumOver_insert (notMem_empty _), sumOver_empty]
    simp only [item, Function.update_self, Function.update_of_ne he]
    exact hh k.val (σ k.val)

theorem edge_form (W : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    edgeProd W σ = ∏ k : ↥(starts σ), W k.val (σ k.val) :=
  (Finset.prod_coe_sort (starts σ) (fun i => W i (σ i))).symm

theorem matching_le [Nonempty V] (hσ : σ ∈ matchings univ) (hK : ∀ i j v w, 0 ≤ K i j v w)
    (ht : ∀ i j, i ≠ j → arg e i = arg e j → (∑ v, K i j v v) ≤ A)
    (hh : ∀ i j, (∑ v, ∑ w, K i j v w ^ 2) ≤ d^2) (hd : 0 ≤ d) :
    (∑ x : P → V, edgeProd (fun i j => K i j (x (arg e i)) (x (arg e j))) σ) ≤
      edgeProd (cost e A d) σ := by
  let x : P → V := fun _ => Classical.arbitrary V
  let D := loops e hσ
  let f := item e K σ
  let g (k : ↥(starts σ)) := sumOver (D ∩ feet e σ k) (f k)
  have hu (k : ↥(starts σ)) : Uses (feet e σ k) (f k) := uses e K k
  have hv (k : ↥(starts σ)) : Uses (feet e σ k) (g k) := (hu k).sumOver
  have hn (k : ↥(starts σ)) (y) : 0 ≤ g k y :=
    sumOver_nonneg (f := f k) (D := D ∩ feet e σ k) (fun _ => hK _ _ _ _) y
  have hde : Disjoint (univ \ D) D := sdiff_disjoint
  have hcover : univ \ D ∪ D = univ := sdiff_union_of_subset (subset_univ D)
  simp only [edge_form]
  change (∑ y, ∏ k, f k y) ≤ _
  rw [← sumOver_univ _ x, ← hcover, sumOver_union hde]
  have he : sumOver D (fun y => ∏ k, f k y) = fun y => ∏ k, g k y :=
    funext (sumOver_prod hu D (one e hσ))
  rw [he]
  refine (sumOver_prod_le hv hn _ (two e hσ) x).trans ?_
  exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
    (fun k _ => item_bound e K hσ hK ht hh hd k x)

/-- Each placement occurs twice. A loop therefore contributes a trace,
while a nonloop contributes only its Hilbert-Schmidt norm. -/
theorem placements [Nonempty V] (hK : ∀ i j v w, 0 ≤ K i j v w)
    (ht : ∀ i j, i ≠ j → arg e i = arg e j → (∑ v, K i j v v) ≤ A)
    (hh : ∀ i j, (∑ v, ∑ w, K i j v w ^ 2) ≤ d^2) (hd : 0 ≤ d) :
    (∑ x : P → V, pairSum (fun i j => K i j (x (arg e i)) (x (arg e j))) univ) ≤
      pairSum (cost e A d) univ := by
  simp only [pairSum_eq_matchings]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ hσ => matching_le e K hσ hK ht hh hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
end
