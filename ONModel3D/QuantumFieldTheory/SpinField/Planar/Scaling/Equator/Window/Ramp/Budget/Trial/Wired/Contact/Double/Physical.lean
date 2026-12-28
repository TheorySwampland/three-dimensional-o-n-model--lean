module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Mono

/-! At a first physical entrance all the prescribed labels are still
intact. Project the strict prefix after deleting the field. This works
also for a graph with the radii remaining from an earlier prefix. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double

open MeasureTheory NonGaussian.Bridge Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring.Patch (field)
open scoped ENNReal

variable {V E : Type} (H : Finset V)

private def push : Entry (· ∈ H) ↪ Entry (gate (· ∈ H)) where
  toFun p := ⟨(p.val.1.map some, some p.val.2),p.property.1,by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact p.property.2.1 j hj, fun _ _ => trivial⟩
  inj' := by
    intro p q he
    have h₁ : p.val.1.map some = q.val.1.map some :=
      congrArg (fun j : Entry (gate (· ∈ H)) => j.val.1) he
    have h₂ : some p.val.2 = some q.val.2 :=
      congrArg (fun j : Entry (gate (· ∈ H)) => j.val.2) he
    refine Subtype.ext (Prod.ext ?_ (Option.some.inj h₂))
    have h₃ := congrArg (List.map (fun i : Option V => i.getD p.val.2)) h₁
    simpa [Function.comp_def] using h₃

private theorem range (p : Entry (gate (· ∈ H))) (hp : p.val.2 ≠ none) :
    p ∈ Set.range (push H) := by
  have hi := p.property.1
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp hp
  rw [hj] at hi
  let u := p.val.1.map (fun i => i.getD j)
  have he : u.map some = p.val.1 := by
    unfold u
    rw [List.map_map,← List.map_id p.val.1]
    conv_lhs => rw [List.map_id]
    refine List.map_congr_left ?_
    rintro (_|i) hi'
    · exact (p.property.2.1 _ hi' trivial).elim
    rfl
  have hu (i) (hi' : i ∈ u) : i ∉ H := by
    have h' : some i ∈ p.val.1 := he ▸ List.mem_map.mpr ⟨i,hi',rfl⟩
    exact p.property.2.1 _ h'
  exact ⟨⟨(u,j),hi,hu,fun _ _ => trivial⟩,Subtype.ext (Prod.ext he hj.symm)⟩

variable [Fintype V] [Fintype E] [DecidableEq V] (g : NonGaussian.Bridge.Graph V E)
  (S : Finset V) {t : ℝ} (ht : 0 ≤ t) (x : V) {q : Option V → ℝ}

private theorem erase_arrival (q : Option V → ℝ) (F : (V → ℝ) → ℝ≥0∞) (j : V) (u : List V) :
    arrival (ghost g S ht) (erase*q) (some x) (some j) (u.map some) (fun l => F (l 0 ∘ some)) =
      arrival g (q ∘ some) x j u (fun l => F (l 0)) := by
  rw [arrival,arrival,vacuum_erase]
  have hm : u.map some ++ [some j] = (u ++ [j]).map some := by simp
  have ht' : ((u ++ [j]).map some).tail = (u ++ [j]).tail.map some := by cases u <;> rfl
  rw [hm, List.head?_map, ht']
  have ha : (u ++ [j]).head?.map some = some (some x) ↔ (u ++ [j]).head? = some x := by
    cases (u ++ [j]).head? <;> simp
  simp only [ha]
  split
  · refine congrArg (· / _) (lift_run g S ht F x _ ?_ ?_)
    · simp [initial,erase]
    funext i
    simp [initial,erase]
  rfl

theorem physical (hq : 0 ≤ q) (hS : S ⊆ H) (hx : x ∉ H)
    (F : Option V → (Option V → ℝ) → ℝ≥0∞) (P : V → (V → ℝ) → ℝ≥0∞)
    (hp : ∀ i, Measurable (P i))
    (h : ∀ i ∈ H, (∃ z : V, z ∉ H ∧ g.jump z i ≠ 0) →
      ∀ r : Option V → ℝ, 0 ≤ r → r ≤ q → r none = q none →
        (∀ j ∈ H, r (some j) = q (some j)) → F (some i) r ≤ P i (r ∘ some)) :
    enter (ghost g S ht) q (some x) (gate (· ∈ H)) F ≤
      enter g (q ∘ some) x (· ∈ H) P := by
  let G := ghost g S ht
  let b (p : Entry (gate (· ∈ H))) := arrival G q (some x) p.val.2 p.val.1
    (fun l => F p.val.2 (l 0))
  have hs : Function.support b ⊆ Set.range (push H) := by
    intro p hp'
    apply range
    intro he
    apply hp'
    unfold b
    rw [he]
    refine Choose.no_jump G q (Option.some_ne_none x) ?_ _
    rintro (_|i) hi
    · exact (p.property.2.1 _ hi trivial).elim
    have hn : i ∉ S := fun h' => p.property.2.1 _ hi (hS h')
    rw [ghost_last, field, ite_eq_right hn, zero_div]
  change (∑' p, b p) ≤ _
  rw [← (push H).injective.tsum_eq hs, enter]
  refine tsum_le_tsum fun p => ?_
  let i := p.val.2
  let u := p.val.1
  have hi : i ∈ H := p.property.1
  have hu (y) (hy : some y ∈ u.map some) : y ∉ H := by
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hy
    exact Option.some.inj he ▸ p.property.2.1 _ hz
  change arrival G q (some x) (some i) (u.map some) (fun l => F (some i) (l 0)) ≤ _
  by_cases ha : ∃ z : V, z ∉ H ∧ g.jump z i ≠ 0
  · have hd (y) (hy : y ∈ u.map some) : erase y = 1 := by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      rfl
    have hm : Measurable (fun r : Option V → ℝ => P i (r ∘ some)) :=
      (hp i).comp (Measurable.of_eval fun y => measurable_pi_apply (some y))
    refine le_trans ?_ (erase_arrival g S ht x q (P i) i u).le
    refine le_trans ?_ (arrival_delete_from G hq erase_nonneg erase_le _ _ hd hm)
    refine arrival_mono G hq fun l hr hq' he => ?_
    have hh : ((erase : Option V → ℝ) * l 0) ∘ some = l 0 ∘ some := by
      funext j
      simp [erase]
    rw [hh]
    exact h i hi ha _ hr hq' (he none (by simp))
      (fun j hj => he (some j) (fun hm' => hu j hm' hj))
  rw [Choose.no_jump G q (show some x ≠ some i from fun e => hx (Option.some.inj e ▸ hi)) ?_]
  · exact zero_le
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  rw [ghost_jump]
  exact not_ne_iff.mp (fun he => ha ⟨z,p.property.2.1 _ hz,he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double
