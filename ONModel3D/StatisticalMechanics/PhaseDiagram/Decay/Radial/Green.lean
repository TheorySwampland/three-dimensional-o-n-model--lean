module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Definition
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Green's identity for the positive lattice Laplacian on cubes and in the
infinite volume, arrival/radial.md, section 将径向量换成轴值和横向通量. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Filter
open Infrared (step)
open scoped Topology

/-- The current of two functions through the bond from `x` in direction `k`. -/
def current (f g : Site → ℝ) (k : Fin 3) (x : Site) : ℝ :=
  f x * g (x + step k) - f (x + step k) * g x

/-- The two layers outside which the current through a cube vanishes. -/
def face (k : Fin 3) (M : ℕ) : Finset Site :=
  (box (M+1)).filter fun x => x k = M ∨ x k = -((M:ℤ)+1)

theorem lap_mul_sub (f g : Site → ℝ) (x : Site) :
    lap f x * g x - f x * lap g x = ∑ k, (current f g k x - current f g k (x - step k)) := by
  simp only [lap, current, Finset.sum_mul, Finset.mul_sum, sub_add_cancel,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem mem_box_coord {r : ℕ} {x : Site} : x ∈ box r ↔ ∀ k, -(r:ℤ) ≤ x k ∧ x k ≤ r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

theorem telescope_box (V : Site → ℝ) (k : Fin 3) (M : ℕ) :
    |∑ x ∈ box M, (V x - V (x - step k))| ≤ ∑ x ∈ face k M, |V x| := by
  classical
  let s : Finset Site := (box M).image fun x => x - step k
  have hs : ∑ x ∈ box M, V (x - step k) = ∑ x ∈ s, V x :=
    (Finset.sum_image fun _ _ _ _ he => sub_left_injective he).symm
  have hm (x : Site) : x ∈ s ↔ x + step k ∈ box M := by
    simp only [s, Finset.mem_image]
    exact ⟨fun ⟨y,hy,he⟩ => by rwa [← he, sub_add_cancel], fun hx => ⟨_,hx,add_sub_cancel_right _ _⟩⟩
  have ha (x : Site) (i : Fin 3) : (x + step k) i = x i + if i = k then 1 else 0 := by
    simp [step, Pi.single_apply]
  rw [Finset.sum_sub_distrib, hs, ← Finset.sum_sdiff_sub_sum_sdiff]
  refine (abs_sub _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  rw [← Finset.sum_union (by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro x hx
  simp only [face, Finset.mem_filter, mem_box_coord]
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
    rw [mem_box_coord] at h1
    rw [hm, mem_box_coord] at h2
    push Not at h2
    obtain ⟨i,hi⟩ := h2
    have hik : i = k := by
      by_contra hne
      have := h1 i
      rw [ha, ite_eq_right hne, add_zero] at hi
      omega
    subst hik
    have := h1 i
    rw [ha, ite_eq_left rfl] at hi
    exact ⟨fun j => by have := h1 j; omega, by omega⟩
  · obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
    rw [hm, mem_box_coord] at h1
    rw [mem_box_coord] at h2
    push Not at h2
    obtain ⟨i,hi⟩ := h2
    have h3 (j : Fin 3) : -(M:ℤ) - 1 ≤ x j ∧ x j ≤ M := by
      have := h1 j
      rw [ha] at this
      split_ifs at this <;> omega
    have h4 := h3 i
    have h5 := h1 i
    rw [ha] at h5
    by_cases hik : i = k
    · subst hik
      exact ⟨fun j => by have := h3 j; omega, by omega⟩
    · rw [ite_eq_right hik] at h5
      omega

theorem green_box (f g : Site → ℝ) (M : ℕ) :
    |∑ x ∈ box M, (lap f x * g x - f x * lap g x)| ≤
      ∑ k, ∑ x ∈ face k M, |current f g k x| := by
  simp only [lap_mul_sub]
  rw [Finset.sum_comm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => telescope_box _ k M)

theorem tendsto_box : Tendsto box atTop atTop := by
  refine tendsto_atTop_finset_of_monotone ?_ fun x => ?_
  · intro m n hmn x hx
    rw [mem_box_coord] at hx ⊢
    exact fun k => by have := hx k; omega
  · refine ⟨∑ k, (x k).natAbs, mem_box_coord.mpr fun k => ?_⟩
    have := Finset.single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega

theorem green_tsum {f g : Site → ℝ} (h1 : Summable fun x => lap f x * g x)
    (h2 : Summable fun x => f x * lap g x)
    (hb : ∀ k, Tendsto (fun M => ∑ x ∈ face k M, |current f g k x|) atTop (𝓝 0)) :
    ∑' x, lap f x * g x = ∑' x, f x * lap g x := by
  have ht := (h1.sub h2).hasSum.comp tendsto_box
  have h0 : Tendsto (fun M => ∑ x ∈ box M, (lap f x * g x - f x * lap g x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M => green_box f g M) ?_
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => hb k
  have he := tendsto_nhds_unique ht h0
  rw [h1.tsum_sub h2] at he
  linarith

theorem card_face (k : Fin 3) (M : ℕ) : (face k M).card ≤ 2 * (2*M+3)^2 := by
  classical
  let t (i : Fin 3) : Finset ℤ :=
    if i = k then {(M:ℤ), -((M:ℤ)+1)} else Finset.Icc (-((M:ℤ)+1)) (M+1)
  have hs : face k M ⊆ Fintype.piFinset t := by
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    simp only [t]
    split_ifs with hi
    · subst hi
      simpa using h2
    · simpa using mem_box_coord.mp h1 i
  refine (Finset.card_le_card hs).trans ?_
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have h1 : (t k).card ≤ 2 := by simpa [t] using Finset.card_le_two
  have h2 : ∏ i ∈ Finset.univ.erase k, (t i).card = (2*M+3)^2 := by
    rw [Finset.prod_congr rfl (g := fun _ => 2*M+3) fun i hi => ?_]
    · simp
    · simp only [t, ite_eq_right (Finset.ne_of_mem_erase hi), Int.card_Icc]
      omega
  rw [h2]
  exact Nat.mul_le_mul_right _ h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
