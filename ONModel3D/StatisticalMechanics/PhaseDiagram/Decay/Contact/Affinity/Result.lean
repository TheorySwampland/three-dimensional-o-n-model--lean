module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Compare

/-! The comparison of plateau/affinity.md (5) for the moments of both copies on a finite set
of slots, with the slots outside this set present as further indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Finset Function Filter FixedCenter.Large.Wick Stiffness.Predict
open scoped Topology


section Embed

variable {ι τ : Type} [DecidableEq ι] [DecidableEq τ]

theorem route_map (f : ι ↪ τ) (C : τ → τ → ℝ) (u : τ → ℝ) (φ : Finset τ → ℝ) :
    ∀ (n : ℕ) (T : Finset ι), T.card = n → ∀ k, route C u φ (f k) (T.map f) =
      route (fun a b => C (f a) (f b)) (fun a => u (f a)) (fun T => φ (T.map f)) k T := by
  intro n
  induction n with
  | zero =>
    intro T hT k
    obtain rfl := card_eq_zero.mp hT
    simp only [map_empty, route_eq _ _ _ _ ∅, sum_empty]
  | succ n ih =>
    intro T hT k
    rw [route_eq, route_eq _ _ _ _ T, sum_map]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [← map_erase, ih _ (by rw [card_erase_of_mem hj, hT, Nat.add_sub_cancel])]

theorem paths_map (f : ι ↪ τ) (C : τ → τ → ℝ) (u : τ → ℝ) (φ : Finset τ → ℝ) (T : Finset ι) :
    paths C u φ (T.map f) =
      paths (fun a b => C (f a) (f b)) (fun a => u (f a)) (fun T => φ (T.map f)) T := by
  rw [paths, paths, sum_map]
  exact sum_congr rfl fun k _ => by rw [← map_erase, route_map f C u φ _ _ rfl]

end Embed

variable {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

theorem avg_restrict {X : Type} [Fintype X] [Nonempty X] (S : Finset τ) (g : (↥S → X) → ℝ) :
    avg (fun σ : τ → X => g fun a => σ a) = avg g := by
  let E := Equiv.piEquivPiSubtypeProd (fun a => a ∈ S) fun _ : τ => X
  have h : (∑ σ : τ → X, g fun a => σ a) = Fintype.card ({a // a ∉ S} → X) * ∑ α, g α := by
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
    have h1 (x : ↥S → X) (y : {a // a ∉ S} → X) : (fun a : ↥S => E.symm (x, y) a) = x := by
      funext a
      simp [E, Equiv.piEquivPiSubtypeProd]
    simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  have hc : (Fintype.card (τ → X) : ℝ) = Fintype.card ({a // a ∉ S} → X) * Fintype.card (↥S → X) := by
    rw [Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul, mul_comm]
  have h0 : (Fintype.card ({a // a ∉ S} → X) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg, h, hc, avg, mul_div_mul_left _ _ h0]

/-- The moments on a set of slots carrying the quadratic factors. -/
theorem moments_restrict (S : Finset τ) (u : τ → κ → ℝ) {C : τ → τ → ℝ}
    (hC : ∀ a a', C a a' = C a' a) (β : τ → ℝ) (e : κ → ℝ) (s : ℝ) (T : Finset ↥S) :
    moments S u (fun a k => s * β a * e k) C
        ((T.map (Embedding.subtype _)).disjSum (T.map (Embedding.subtype _))) =
      square (fun a : ↥S => β a) e (fun a a' => C a a') s T := by
  rw [square, moments, moments, ← avg_restrict S]
  refine congrArg avg (funext fun σ => ?_)
  let f : ↥S ↪ τ := Embedding.subtype _
  have h1 : (T.map f).disjSum (T.map f) = (T.disjSum T).map (f.sumMap f) := by
    ext x
    rcases x with x | x <;> simp [Embedding.sumMap]
  have hr (a : ↥S) : reading S u σ (f a) = reading univ (fun _ _ => (0:ℝ)) (fun a : ↥S => σ a) a := by
    have ha : f a ∈ S := a.property
    simp only [reading, ha, mem_univ, ite_true]
    rfl
  change pairing S u _ C σ ((T.map f).disjSum (T.map f)) = _
  rw [h1, pairing, double, matching_embed]
  · refine matching_congr (fun s _ => ?_) fun s _ s' _ _ => ?_
    · have hb : base ((f.sumMap f) s) = f (base s) := by rcases s with s | s <;> rfl
      simp only [hb, Stiffness.Predict.read, hr]
      rfl
    · have hb (s : ↥S ⊕ ↥S) : base ((f.sumMap f) s) = f (base s) := by rcases s with s | s <;> rfl
      simp only [hb, hr]
      rfl
  · intro x y
    simp only [hC (base x), mul_comm (reading S u σ (base x) _)]

/-- The comparison of the field `t` with the zero field on the slots of `S`. -/
theorem comparison (S : Finset τ) (u : τ → κ → ℝ) {β : τ → ℝ} (hβ : ∀ a, 0 ≤ β a) {e : κ → ℝ}
    (he : ∑ k, e k ^ 2 = 1) {C : τ → τ → ℝ} {L : ℕ → List (τ → ℝ)} (hL : ∀ n, ∀ y ∈ L n, ∀ a, 0 ≤ y a)
    (hC : ∀ a a', Tendsto (fun n => blend (L n) a a') atTop (𝓝 (C a a'))) {t : ℝ} (ht : 0 < t)
    {r : Finset τ → ℝ} (hr : ∀ T, 0 < r T) :
    let m := fun (s : ℝ) (T : Finset τ) => moments S u (fun a k => s * β a * e k) C (T.disjSum T)
    0 < m 0 S → 0 < m t S → √(m 0 S / m t S) * paths (fun a a' => 2 * C a a') β (m t) S ≤
      paths (fun a a' => 2 * C a a') β (fun T => (r T * m t T + (r T)⁻¹ * m 0 T) / 2) S := by
  intro m h0 h1
  let f : ↥S ↪ τ := Embedding.subtype _
  have hCs (a a') : C a a' = C a' a := tendsto_nhds_unique (hC a a') (by
    simpa only [blend_comm] using hC a' a)
  have hS : (univ : Finset ↥S).map f = S := by
    ext a
    simp [f]
  have hm (s : ℝ) (T : Finset ↥S) : m s (T.map f) =
      square (fun a : ↥S => β a) e (fun a a' => C a a') s T := moments_restrict S u hCs β e s T
  have hmS (s : ℝ) : m s S = square (fun a : ↥S => β a) e (fun a a' => C a a') s univ := by
    rw [← hm, hS]
  have hb (M : List (τ → ℝ)) (a a' : ↥S) :
      blend (M.map fun y (a : ↥S) => y a) a a' = blend M a a' := by
    induction M with
    | nil => rfl
    | cons y M ih => simp only [List.map_cons, blend, ih]
  have key := square_le (β := fun a : ↥S => β a) (e := e) (C := fun a a' => C a a') (t := t)
    (r := fun T => r (T.map f)) (fun a => hβ a) he (L := fun n => (L n).map fun y a => y a)
    (fun n y hy a => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hL n z hz a) (fun a a' => by simpa only [hb] using hC a a') ht (fun T => hr _)
    (by rw [← hmS]; exact h0) (by rw [← hmS]; exact h1)
  have hp (φ : Finset τ → ℝ) : paths (fun a a' => 2 * C a a') β φ S =
      paths (fun a a' : ↥S => 2 * C a a') (fun a => β a) (fun T => φ (T.map f)) univ := by
    conv_lhs => rw [← hS]
    exact paths_map f _ _ _ _
  rw [hp, hp, hmS, hmS]
  simp only [hm]
  exact key

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
