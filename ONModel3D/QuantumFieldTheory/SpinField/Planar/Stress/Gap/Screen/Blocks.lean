module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Numerator

/-!
# Local replacement in a finite family of separated field blocks

Every activation clears the neighboring blocks first. The number of
choices erased by a replacement depends only on the degree bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Blocks

open Classical

variable {I : Type} {G : Finset I} {N : I → Finset I} {j : I} {S : Finset I}

variable [DecidableEq I]

def family (G : Finset I) (N : I → Finset I) : Finset (Finset I) :=
  G.powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ N i)

def edit (N : I → Finset I) (j : I) (S : Finset I) := insert j (S \ N j)

theorem empty_mem (G : Finset I) (N : I → Finset I) : ∅ ∈ family G N := by
  simp [family]

theorem mem_family :
    S ∈ family G N ↔ S ⊆ G ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ N i :=
  Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)

theorem edit_mem (hj : j ∈ G) (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (h : S ∈ family G N) : edit N j S ∈ family G N := by
  obtain ⟨hS, hsep⟩ := mem_family.mp h
  refine mem_family.mpr ⟨Finset.insert_subset hj (Finset.sdiff_subset.trans hS), ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hy).resolve_left hxy.symm)).2
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact fun he => (Finset.mem_sdiff.mp hx).2 (hsym _ _ he)
  exact hsep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy

theorem edit_injective (hj : j ∈ N j) {T : Finset I} (he : edit N j S = edit N j T)
    (hh : S ∩ N j = T ∩ N j) : S = T := by
  ext x
  by_cases hx : x ∈ N j
  · have hz := Finset.ext_iff.mp hh x
    simpa only [Finset.mem_inter, hx, and_true] using hz
  · have hz := Finset.ext_iff.mp he x
    have hxy : x ≠ j := fun h => hx (h.symm ▸ hj)
    simpa only [edit, Finset.mem_insert, Finset.mem_sdiff, hxy, hx, not_false_eq_true,
      and_true, false_or] using hz

theorem multiplicity (G : Finset I) (hj : j ∈ N j) (T : Finset I) :
    ((family G N).filter fun S => edit N j S = T).card ≤ 2 ^ (N j).card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S => S ∩ N j) ?_ ?_
  · exact fun _ _ => Finset.mem_powerset.mpr Finset.inter_subset_right
  intro S hS S' hS' h
  exact edit_injective hj ((Finset.mem_filter.mp hS).2.trans
    (Finset.mem_filter.mp hS').2.symm) h

theorem sum_edit {K : ℕ} (hj : j ∈ G) (hj' : j ∈ N j)
    (hsym : ∀ i j, j ∈ N i → i ∈ N j) (hk : (N j).card ≤ K)
    (F : Finset I → ℝ) (hf : ∀ S, 0 ≤ F S) :
    ∑ S ∈ family G N, F (edit N j S) ≤ (2:ℝ)^K * ∑ T ∈ family G N, F T := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := edit N j) (fun _ h => edit_mem hj hsym h),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  have hcard : (((family G N).filter fun S => edit N j S = T).card : ℝ) ≤ (2:ℝ)^K := by
    exact_mod_cast (multiplicity G hj' T).trans (Nat.pow_le_pow_right (by decide) hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (hf T))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact le_of_eq (Finset.sum_congr rfl fun S h => congrArg F (Finset.mem_filter.mp h).2)

variable {V : Type} {X : Finset V} {C : ℝ} {K : ℕ}

theorem average (P : I → V → Prop) (U : Finset I → V → ℝ)
    (hn : ∀ i, i ∈ N i) (hsym : ∀ i j, j ∈ N i → i ∈ N j) (hk : ∀ i, (N i).card ≤ K)
    (hx : ∀ x ∈ X, ∃ i ∈ G, P i x) (hU : ∀ S x, 0 ≤ U S x) (hc : 0 ≤ C)
    (hedit : ∀ S ∈ family G N, ∀ j ∈ G, ∀ x ∈ X, P j x → U S x ≤ C * U (edit N j S) x) :
    ∑ S ∈ family G N, ∑ x ∈ X, U S x ≤
      C * (2:ℝ)^K * ∑ S ∈ family G N, ∑ x ∈ X, if ∃ i ∈ S, P i x then U S x else 0 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := family G N), Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx' => ?_
  obtain ⟨j, hj, hjx⟩ := hx x hx'
  let F (S : Finset I) := if ∃ i ∈ S, P i x then U S x else 0
  have hf (S) : 0 ≤ F S := ite_nonneg (hU _ _) le_rfl
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_edit hj (hn _) hsym (hk _) F hf) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S hs => ?_
  rw [show F (edit N j S) = U (edit N j S) x from
    ite_eq_left ⟨j, Finset.mem_insert_self _ _, hjx⟩]
  exact hedit _ hs _ hj _ hx' hjx

end Blocks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
