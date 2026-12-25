module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Gap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Result

/-! The separated moments of the marks in the two outer cubes of twoplane/regular.md,
averaged over the ends of the open chain in the two inner cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub radius_le)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

private theorem doubled_list {I : Type} [Fintype I] {X : List Site} (e : Fin X.length ↪ I)
    (x : I → Site) (hx : ∀ k, x (e k) = X.get k) (y : Bool → Site) (Q : Finset Bool) :
    doubled x y (Finset.univ.map e) Q = (↑(X ++ X) : Multiset Site) + Q.val.map y := by
  have h : (Finset.univ.map e).val.map x = (X : Multiset Site) := by
    rw [Finset.map_val,Multiset.map_map]
    have : x ∘ e = X.get := funext hx
    rw [this,Fin.univ_val_map,List.ofFn_get]
  rw [doubled,h,Multiset.coe_add]

/-- Marks at distance `l` from each other and two ends at distance `s` from everything. -/
theorem mark_bound (e : Exchange i j ν) (q : Reflected i j ν) (p : Profile i j ν) (hρ : 0 ≤ ρ)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X Y : List Site) (u v : Site) (l s : ℕ), 1 ≤ l → 1 ≤ s →
      X.length + Y.length = m → (X ++ Y).Pairwise (fun x y => (l:ℝ) ≤ dist x y) →
      (∀ z ∈ X ++ Y, s ≤ radius (u - z) ∧ s ≤ radius (v - z)) → s ≤ radius (u - v) →
      table i j ν ↑(X ++ X) ↑(u :: v :: (Y ++ Y)) ≤
        C * (envelope i j ν ρ (min l s) ^ m * axial i j ν (s / 4)) := by
  obtain ⟨C,hC,h⟩ := separated e q p hρ (m + 2)
  refine ⟨C,hC,fun X Y u v l s hl hs hm hp hz huv => ?_⟩
  obtain ⟨pX,pY,pXY⟩ := List.pairwise_append.mp hp
  let x : Fin X.length ⊕ Fin Y.length → Site := Sum.elim X.get Y.get
  let y : Bool → Site := fun a => cond a v u
  have hmem (k) : x k ∈ X ++ Y := by
    rcases k with k | k
    · exact List.mem_append_left _ (List.get_mem _ _)
    · exact List.mem_append_right _ (List.get_mem _ _)
  have cast {a b : Site} (h : (l:ℝ) ≤ dist a b) : l ≤ radius (a - b) := by
    rw [← radius_sub] at h; exact_mod_cast h
  have pair {Z : List Site} (hZ : Z.Pairwise fun x y => (l:ℝ) ≤ dist x y)
      (a b : Fin Z.length) (hab : a ≠ b) : l ≤ radius (Z.get a - Z.get b) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact cast (List.pairwise_iff_get.mp hZ a b h)
    · rw [radius_comm]; exact cast (List.pairwise_iff_get.mp hZ b a h)
  have hx (a b) (hab : a ≠ b) : l ≤ radius (x a - x b) := by
    rcases a with a | a <;> rcases b with b | b
    · exact pair pX a b fun h => hab (by rw [h])
    · exact cast (pXY _ (List.get_mem _ _) _ (List.get_mem _ _))
    · rw [radius_comm]; exact cast (pXY _ (List.get_mem _ _) _ (List.get_mem _ _))
    · exact pair pY a b fun h => hab (by rw [h])
  have hy (k) (a : Bool) : s ≤ radius (y a - x k) := by
    cases a
    exacts [(hz _ (hmem k)).1,(hz _ (hmem k)).2]
  have hh := h x y (fun _ => min l s) (fun _ => s) (fun _ => by omega)
    (fun a b hab => le_max_of_le_right ((min_le_left _ _).trans (hx a b hab)))
    (fun k a => le_max_of_le_right ((min_le_right _ _).trans (hy k a)))
    (fun a k => le_max_of_le_right (hy k a)) (by
      rintro (_ | _) (_ | _) hab
      · exact (hab rfl).elim
      · exact le_max_of_le_right huv
      · exact le_max_of_le_right (by rw [radius_comm]; exact huv)
      · exact (hab rfl).elim)
    (Finset.univ.map .inl) (Finset.univ.map .inr) ∅ Finset.univ (by
      simp [Finset.disjoint_left]) (by simp) (by simp; omega)
  rw [doubled_list _ x (fun _ => rfl),doubled_list _ x (fun _ => rfl)] at hh
  have he : (↑(Y ++ Y) : Multiset Site) + (Finset.univ : Finset Bool).val.map y =
      ↑(u :: v :: (Y ++ Y)) := by
    have : (Finset.univ : Finset Bool).val.map y = {u,v} := by
      rw [Multiset.pair_comm]; rfl
    rw [this,add_comm]; rfl
  rw [he,Finset.empty_val,Multiset.map_zero,add_zero] at hh
  refine hh.trans_eq ?_
  rw [Finset.prod_const,Finset.empty_union,Finset.prod_const]
  have hc : (Finset.univ.map .inl ∪ Finset.univ.map .inr :
      Finset (Fin X.length ⊕ Fin Y.length)).card = m := by
    rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left])]
    simpa using hm
  rw [hc,Finset.card_univ,Fintype.card_bool,Real.sq_sqrt (p.pos _).le,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
