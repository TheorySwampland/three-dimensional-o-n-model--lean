module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Cut

/-! Geometric counting for concentric cuts. A lattice bond crosses at most
one shell. Both endpoints contribute with multiplicity at most six. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Finset PhaseDiagram
open PhaseDiagram.Decay.Radial
open QuantumFieldTheory.SpinField.Critical.Cut
  (crossing mem_crossing crossing_disjoint crossing_ends)

variable {T W : Site → ℝ} {r q m : ℕ} {e : LatticeBond}

theorem crossing_lower (he : e ∈ crossing (box r)) : r ≤ rad e.1 ∧ r ≤ rad (target e) := by
  have h1 : rad (target e) ≤ rad e.1 + 1 := rad_add_step_le e.1 e.2
  have h2 : rad e.1 ≤ rad (target e) + 1 := rad_le_add_step e.1 e.2
  rcases mem_crossing.mp he with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [mem_box_iff] at h <;> omega

/-- Endpoint counting by projection along one of three lattice directions. -/
theorem endpoint_sum (hW : ∀ x, 0 ≤ W x) (hS : Summable W) (A : Finset LatticeBond)
    (f : LatticeBond → Site) (hi : Function.Injective fun e => (f e, e.2)) :
    ∑ e ∈ A, W (f e) ≤ 3 * ∑' x, W x := by
  let S := A.image f
  have he : (∑ p ∈ S ×ˢ (univ : Finset (Fin 3)), W p.1) = 3 * ∑ x ∈ S, W x := by
    rw [sum_product, mul_sum]
    simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hS.sum_le_tsum S fun x _ => hW x)
    (by norm_num : (0 : ℝ) ≤ 3))
  rw [← he]
  refine sum_le_sum_of_injOn (fun e : LatticeBond => (f e,e.2)) hi.injOn ?_
    (fun _ _ => le_rfl) (fun p _ _ => hW p.1)
  intro z hz
  obtain ⟨e, ha, rfl⟩ := mem_image.mp hz
  exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩

/-- Compare the total mass of cuts with an arbitrary weighted majorant. -/
theorem shell_sum {c : ℝ} (hW : ∀ x, 0 ≤ W x) (hS : Summable W)
    (hc : ∀ x, q ≤ rad x → c * T x ≤ W x) (m : ℕ) :
    c * (∑ r ∈ Ico q m, ∑ e ∈ crossing (box r), ends T 0 e) ≤ 6 * ∑' x, W x := by
  let A := (Ico q m).biUnion (fun r => crossing (box r))
  have hp : (↑(Ico q m) : Set ℕ).PairwiseDisjoint (fun r => crossing (box r)) := by
    intro r _ s _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact crossing_disjoint h
    exact (crossing_disjoint h).symm
  have h1 := endpoint_sum hW hS A Prod.fst (fun _ _ h => h)
  have h2 := endpoint_sum hW hS A target (by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    obtain ⟨hx, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel hx) rfl)
  rw [← sum_biUnion hp, mul_sum]
  have h3 : (∑ e ∈ A, c * ends T 0 e) ≤ ∑ e ∈ A, (W e.1 + W (target e)) := by
    refine sum_le_sum fun e he => ?_
    obtain ⟨r, hr, he⟩ := mem_biUnion.mp he
    have hq := (mem_Ico.mp hr).1
    have ht := crossing_lower he
    rw [ends, sub_zero, sub_zero, mul_add]
    exact add_le_add (hc _ (hq.trans ht.1)) (hc _ (hq.trans ht.2))
  rw [sum_add_distrib] at h3
  exact h3.trans ((add_le_add h1 h2).trans_eq (by ring))

theorem shell_second (hT : ∀ x, 0 ≤ T x)
    (hs : Summable fun x => (rad x : ℝ) ^ 2 * T x) (q m : ℕ) :
    (q : ℝ) ^ 2 * (∑ r ∈ Ico q m, ∑ e ∈ crossing (box r), ends T 0 e) ≤
      6 * ∑' x, (rad x : ℝ) ^ 2 * T x := by
  refine shell_sum (fun x => mul_nonneg (sq_nonneg _) (hT x)) hs (fun x hx => ?_) m
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg q)
    (Nat.cast_le.mpr hx) _) (hT x)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
