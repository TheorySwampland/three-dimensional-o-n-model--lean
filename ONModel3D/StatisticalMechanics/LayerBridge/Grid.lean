module

public import ONModel3D.StatisticalMechanics.LayerBridge.Face
import ONModel3D.StatisticalMechanics.LayerChain.Color
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-! A positive density of disjoint insertion windows within a section,
ising-ii/lateral.md, lines 18–24 and 57–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter LayerChain PhaseDiagram.Pressure

private theorem largest_class {m : ℕ} (hm : 0 < m) (p : Site → Fin m) (I : Finset Site) :
    ∃ i, I.card ≤ m * (I.filter fun x => p x = i).card := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin m => (I.filter fun x => p x = j).card) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := p) (s := I) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) hi

theorem exists_grid {k : Fin 3} {S : Finset Site} (hS : ∀ x ∈ S, x k = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∃ J : Finset Site,
      (∀ x ∈ J, x k = 0) ∧ (∀ x ∈ J, move x S ⊆ face k L) ∧
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (move x S) (move y S)) ∧
      ((face k L).card : ℝ) ≤ C * J.card := by
  obtain ⟨m, p, hm, hp⟩ := exists_coloring S
  obtain ⟨R, hR⟩ := (eventually_subset_box S).exists
  refine ⟨4 * m, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * R)] with L hL
  -- Reserving a rim of width R leaves at least a quarter of the full area.
  have harea : (face k L).card ≤ 4 * (face k (L-R)).card := by
    rw [face_card, face_card, show (4 : ℕ) = 2^2 by decide, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  obtain ⟨i, hi⟩ := largest_class hm p (face k (L-R))
  let J := (face k (L-R)).filter (fun x => p x = i)
  have hJ : J ⊆ face k (L-R) := Finset.filter_subset _ _
  refine ⟨J, fun x hx => Prism.face_flat _ _ x (hJ hx), ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hy
    change x + u = y at he
    subst y
    obtain ⟨hx', hk⟩ := Finset.mem_filter.mp (hJ hx)
    refine Finset.mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun j => ?_, ?_⟩
    · have hxj := (box_mem_iff x (L-R)).mp hx' j
      have huj := (box_mem_iff u R).mp (hR hu) j
      rw [Pi.add_apply]
      omega
    · rw [Pi.add_apply, hk, hS u hu, add_zero]
  · exact fun x hx y hy hxy => hp x y hxy
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · have hle : (face k L).card ≤ 4 * m * J.card := by
      rw [mul_assoc]
      exact harea.trans (Nat.mul_le_mul_left _ hi)
    exact_mod_cast hle

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
