module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost

/-! Removing field bonds increases the partition ratio along any given path. A prefix that has not visited the field can retain exactly its bare jump rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open Ring.Patch (field)
open scoped ENNReal

namespace Exterior

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (g : Bridge.Graph V E)
    {S T : Finset V} {t : ℝ} (ht : 0 ≤ t) {p r : Option V → ℝ}

theorem vacuum_subset (hT : T ⊆ S) (h : r ≤ p) :
    (ENNReal.ofReal (vacuum (ghost g S ht) p))⁻¹ * ENNReal.ofReal (vacuum (ghost g S ht) r) ≤
      (ENNReal.ofReal (vacuum (ghost g T ht) p))⁻¹ * ENNReal.ofReal (vacuum (ghost g T ht) r) := by
  classical
  let G := ghost g S ht
  let H := ghost g T ht
  have hw (s : Option V → ℝ) (e : E ⊕ V) :
      H.weaken s e = if Sum.elim (fun _ => False) (fun y => y ∈ S ∧ y ∉ T) e
        then 0 else G.weaken s e := by
    cases e with
    | inl e => simp [G,H,ghost,Bridge.Graph.weaken]
    | inr x =>
      by_cases hx : x ∈ T
      · simp [G,H,ghost,Bridge.Graph.weaken,field,hx,hT hx]
      by_cases hy : x ∈ S <;> simp [G,H,ghost,Bridge.Graph.weaken,field,hx,hy]
  have hr : H.weaken r ≤ G.weaken r := by
    intro e
    rw [hw]
    split
    · exact G.weaken_nonneg r e
    · exact le_rfl
  have hv : vacuum G r * vacuum H p ≤ vacuum H r * vacuum G p := by
    refine OrderedPhase.Radial.rotor_partition_lattice G.charge (H.weaken_nonneg r)
      hr (H.weaken_mono h) ?_
    intro e
    simp only [Pi.sub_apply,hw]
    split
    · simpa using G.weaken_mono h e
    · rw [sub_self,sub_self]
  have he := ENNReal.ofReal_le_ofReal
    ((div_le_div_iff₀ (vacuum_pos G p) (vacuum_pos H p)).mpr hv)
  rwa [ENNReal.ofReal_div_of_pos (vacuum_pos G p),ENNReal.ofReal_div_of_pos (vacuum_pos H p),
    ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul] at he

theorem run_physical (S T : Finset V) (a : Option V) (w : List (Option V))
    (hu : ∀ i ∈ a :: w, i ≠ none) (f : History (Option V) → ℝ≥0∞) :
    run (ghost g S ht) a w f = run (ghost g T ht) a w f := by
  induction w generalizing a with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨ha,hj,hw⟩ := by simpa only [List.forall_mem_cons] using hu
    cases a with
    | none => exact (ha rfl).elim
    | some a =>
      cases j with
      | none => exact (hj rfl).elim
      | some j =>
        funext k
        rw [run_cons,run_cons,ghost_jump,ghost_jump,ih _ (List.forall_mem_cons.mpr ⟨hj,hw⟩)]

variable {a j : Option V} {w : List (Option V)} {F : (Option V → ℝ) → ℝ≥0∞}

theorem compare (hT : T ⊆ S) (hp : 0 ≤ p) (hF : Measurable F)
    (hu : ∀ i ∈ w, i ≠ none)
    (he : ∀ x : V, w.getLast? = some (some x) → j = none → x ∈ S → x ∈ T) :
    arrival (ghost g S ht) p a j w (fun h => F (h 0)) ≤
      arrival (ghost g T ht) p a j w (fun h => F (h 0)) := by
  let G := ghost g S ht
  let H := ghost g T ht
  have hm (U : Bridge.Graph (Option V) (E ⊕ V)) : Measurable (fun h : History (Option V) =>
      F (h 0) * ENNReal.ofReal (vacuum U (h 0))) :=
    (hF.comp (measurable_pi_apply 0)).mul
      (((continuous_vacuum U).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
  unfold arrival
  split
  · rename_i h
    have hr (f : History (Option V) → ℝ≥0∞) :
        run G a (w ++ [j]).tail f = run H a (w ++ [j]).tail f := by
      cases w with
      | nil => rfl
      | cons i w =>
        simp only [List.cons_append,List.head?_cons,Option.some.injEq] at h
        subst i
        have hj : G.jump (finish a w) j = H.jump (finish a w) j := by
          have hv := hu _ (finish_mem a w)
          cases hy : finish a w with
          | none => exact (hv hy).elim
          | some y =>
            cases j with
            | some j => exact (ghost_jump g S ht y j).trans (ghost_jump g T ht y j).symm
            | none =>
              have hk := he y ((finish_last a w).trans (congrArg some hy)) rfl
              unfold G H
              rw [ghost_last,ghost_last]
              by_cases hs : y ∈ S
              · rw [field,field,ite_eq_left hs,ite_eq_left (hk hs)]
              · rw [field,field,ite_eq_right hs,ite_eq_right (show y ∉ T from fun h => hs (hT h))]
        simp only [List.cons_append,List.tail_cons,run_append]
        have hk : run G (finish a w) [j] f = run H (finish a w) [j] f := by
          funext v
          simp only [run_cons,hj]
          rfl
        rw [hk]
        exact run_physical g ht S T a w hu _
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← run_const_mul G _ _ _ (hm G),
      ← run_const_mul H _ _ _ (hm H),hr]
    refine run_mono H _ _ (show 0 ≤ (initial p) 0 from hp) ?_
    intro v _ hv _ _
    rw [mul_left_comm,mul_left_comm _ (F _)]
    exact mul_le_mul_right (vacuum_subset g ht hT hv) _
  · exact le_rfl

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
