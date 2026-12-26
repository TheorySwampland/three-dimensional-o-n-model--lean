module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Exchange

/-! Cancellation in all high rows reduces the row action exactly to mixed
differences, with no interpolation constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {r k : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b : ℝ}

/-- A high kernel in the indicated slots and the identity elsewhere. -/
structure Stencil (o : Site) (D : Finset (Fin r)) (d : Fin r → ℕ) (k : ℕ) (b : ℝ)
    (H : Fin r → Site → Site → ℝ) : Prop where
  order : 1 ≤ k
  high : ∀ i ∈ D, High o (d i) k b (H i)
  other : ∀ i ∉ D, d i = 1 ∧ H i = fun x y => if x = y then 1 else 0

theorem Stencil.side (h : Stencil o D d k b H) (i) : 1 ≤ d i := by
  by_cases hi : i ∈ D
  · exact (h.high i hi).side
  exact (h.other i hi).1.ge

theorem Stencil.local_row (h : Stencil o D d k b H) (i) : Local o (d i) (max 1 b) (H i) := by
  by_cases hi : i ∈ D
  · obtain ⟨hs,hu,a,ha,he⟩ := (h.high i hi).toLocal
    exact ⟨hs,hu,a,ha,fun x y => (he _ _).trans (by gcongr; exact le_max_right _ _)⟩
  rw [(h.other i hi).1,(h.other i hi).2]
  refine ⟨le_rfl,fun x y he => ?_,1,.inr rfl,fun x y => ?_⟩
  · rw [cell_one]
    split at he
    · subst y; simp
    contradiction
  rw [sub_self,abs_zero]
  positivity

theorem Stencil.kill (h : Stencil o D d k b H) (x : Fin r → Site) (f : (Fin r → Site) → ℝ)
    {i : Fin r} (hi : i ∈ D) (hu : i ∉ U) :
    rows (fun _ => o) d H (fun y => f (shifted x (y-x) U)) x = 0 := by
  have ha : ∑ v ∈ cell o (d i) (x i), H i (x i) v = 0 := by
    simpa using (h.high i hi).kill (x i) (fun _ => 0) fun _ => h.order
  exact pi_kill (S := fun j => cell o (d j) (x j)) (a := fun j => H j (x j))
    (i := i) ⟨_,mem_cell_self _ (h.side i) _⟩ ha _ fun y v => congrArg f (by
      funext j
      by_cases hj : j = i
      · subst j; simp [shifted,hu]
      simp [shifted,hj])

theorem Stencil.full (h : Stencil o D d k b H) (x : Fin r → Site) (f : (Fin r → Site) → ℝ) :
    rows (fun _ => o) d H (fun y => f (shifted x (y-x) D)) x = rows (fun _ => o) d H f x := by
  refine sum_congr rfl fun y _ => ?_
  by_cases he : (∏ i, H i (x i) (y i)) = 0
  · rw [he,zero_mul,zero_mul]
  have hy : shifted x (y-x) D = y := by
    funext i
    by_cases hi : i ∈ D
    · simp [shifted,hi]
    have ht : x i = y i := by
      by_contra hn
      exact he (prod_eq_zero (mem_univ i) (by simp [(h.other i hi).2,hn]))
    simp [shifted,hi,ht]
  simp only [hy]

theorem Stencil.mixed (h : Stencil o D d k b H) (x : Fin r → Site) (f : (Fin r → Site) → ℝ) :
    rows (fun _ => o) d H (fun y => Fine.mixed D f x (y-x)) x = rows (fun _ => o) d H f x := by
  have he : rows (fun _ => o) d H (fun y => Fine.mixed D f x (y-x)) x =
      ∑ U ∈ D.powerset, (-1:ℝ)^(#D - #U) *
        rows (fun _ => o) d H (fun y => f (shifted x (y-x) U)) x := by
    simp only [rows,Fine.mixed,alt,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,sum_eq_single_of_mem D (mem_powerset.mpr Subset.rfl),h.full]
  · simp
  intro U hU hUD
  obtain ⟨i,hi,hn⟩ := not_subset.mp fun ht => hUD (Subset.antisymm (mem_powerset.mp hU) ht)
  rw [h.kill _ _ hi hn,mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
