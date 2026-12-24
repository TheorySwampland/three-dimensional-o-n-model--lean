module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Spread
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Average

/-! Spread paths in one coordinate direction, and in all six directions with equal
weight. The six cones only meet at the start, so every other site is used with
probability at most one sixth, continuity/stem.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {u z : Site} {n : ℕ}

private theorem cone_unique {i i' : Fin 3} {b b' : Bool} {m p q m' p' q' : ℕ} (hm : 1 ≤ m)
    (hp : 4*p ≤ m) (hq : 4*q ≤ m) (hm' : 1 ≤ m') (hp' : 4*p' ≤ m') (hq' : 4*q' ≤ m')
    (h : spot u i b m p q = spot u i' b' m' p' q') : i = i' ∧ b = b' := by
  have h₀ (k : Fin 3) := congrFun h k
  simp only [spot, add_right_inj] at h₀
  have hi : i = i' := by
    by_contra hne
    have h₁ := h₀ i
    have h₂ := h₀ i'
    rw [ite_eq_left rfl, ite_eq_right hne] at h₁
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at h₂
    cases b <;> cases b' <;> split_ifs at h₁ h₂ <;> omega
  subst hi
  have h₁ := h₀ i
  rw [ite_eq_left rfl, ite_eq_left rfl] at h₁
  refine ⟨rfl, ?_⟩
  cases b <;> cases b' <;> simp at h₁ ⊢ <;> omega

theorem slopes_nonempty (n : ℕ) : (slopes n).Nonempty := by
  rw [← Finset.card_pos, slopes_card]
  positivity

/-- The six signed directions with the lengths and slopes. -/
def six (n : ℕ) : Finset ((Fin 3 × Bool) × (ℕ × ℕ × ℕ)) := Finset.univ ×ˢ slopes n

theorem six_card (n : ℕ) : ((six n).card : ℝ) = 6 * (slopes n).card := by
  simp [six]

private theorem direction_spot {ω : ℕ × ℕ × ℕ} {i : Fin 3} {b : Bool} (hn : 0 < n)
    (hω : ω ∈ slopes n) (hz : z ∈ trail u i b n ω) (hzu : z ≠ u) :
    ∃ m p q, 1 ≤ m ∧ 4*p ≤ m ∧ 4*q ≤ m ∧ z = spot u i b m p q := by
  obtain ⟨m, p, q, hm, _, hp, hq, he, _⟩ := trail_spot hω hn hz hzu
  exact ⟨m, p, q, hm, hp, hq, he⟩

/-- Away from the start only one direction contributes. -/
private theorem six_count (hn : 0 < n) (hzu : z ≠ u) {q : (Fin 3 × Bool) × (ℕ × ℕ × ℕ) → Prop}
    (hq : ∀ ω ∈ six n, q ω → z ∈ trail u ω.1.1 ω.1.2 n ω.2) :
    ((six n).filter q).card = 0 ∨ ∃ d : Fin 3 × Bool,
      ((six n).filter q).card ≤ ((slopes n).filter fun ω => q (d,ω)).card := by
  rcases ((six n).filter q).eq_empty_or_nonempty with h | ⟨⟨d, ω₀⟩, h₀⟩
  · exact .inl (by rw [h, Finset.card_empty])
  right
  obtain ⟨h₀, hq₀⟩ := Finset.mem_filter.mp h₀
  refine ⟨d, Finset.card_le_card_of_injOn Prod.snd ?_ ?_⟩
  all_goals
    have key : ∀ e ω, (e,ω) ∈ (six n).filter q → e = d ∧ ω ∈ slopes n ∧ q (e,ω) := by
      intro e ω h
      obtain ⟨h, hqω⟩ := Finset.mem_filter.mp h
      obtain ⟨m, p, r, hm, hp, hr, he⟩ := direction_spot hn (Finset.mem_product.mp h).2
        (hq _ h hqω) hzu
      obtain ⟨m', p', r', hm', hp', hr', he'⟩ := direction_spot hn (Finset.mem_product.mp h₀).2
        (hq _ h₀ hq₀) hzu
      obtain ⟨h₁, h₂⟩ := cone_unique hm hp hr hm' hp' hr' (he.symm.trans he')
      exact ⟨Prod.ext h₁ h₂, (Finset.mem_product.mp h).2, hqω⟩
  · rintro ⟨e, ω⟩ h
    obtain ⟨rfl, h₁, h₂⟩ := key e ω h
    exact Finset.mem_filter.mpr ⟨h₁, h₂⟩
  · rintro ⟨e, ω⟩ h ⟨e', ω'⟩ h' he
    exact Prod.ext ((key e ω h).1.trans (key e' ω' h').1.symm) he

theorem trail_box {ω : ℕ × ℕ × ℕ} (hn : 0 < n) (hω : ω ∈ slopes n) (i : Fin 3) (b : Bool) :
    trail u i b n ω ⊆ move u (box (2*n)) := fun z hz => by
  refine mem_move_box.mpr (dist_le_iff.mp ?_)
  push_cast
  exact trail_near hω hn hz

private theorem trail_length {ω : ℕ × ℕ × ℕ} (hω : ω ∈ slopes n) (i : Fin 3) (b : Bool) :
    (trail u i b n ω).card ≤ 6*n+1 := by
  have := (mem_slopes.mp hω).1.2
  exact trail_card.trans (by omega)

/-- Paths in one direction. The constants do not depend on the length. -/
theorem ray_direction (hn : 0 < n) (u : Site) (i : Fin 3) (b : Bool) :
    ∃ p e : Site → ℝ, RayLaw n u p e 1296 36 :=
  ⟨_, _, rayLaw_of_paths (slopes_nonempty n) (P := trail u i b n) (v := tip u i b n)
    (fun ω hω => trail_joined hn (mem_slopes.mp hω).2.1 (mem_slopes.mp hω).2.2)
    (fun _ _ => start_mem) (fun _ _ => tip_mem) (fun ω hω => trail_box hn hω i b)
    (fun ω hω => trail_length hω i b)
    (fun z => fraction_le (slopes_nonempty n) (by positivity) (trail_count hn u z i b))
    fun z => fraction_le (slopes_nonempty n) (by positivity) (tip_count hn u z i b)⟩

/-- Six groups of paths. A site other than the start has probability at most one sixth. -/
theorem ray_six (hn : 0 < n) (u : Site) :
    ∃ p e : Site → ℝ, RayLaw n u p e 1296 36 ∧ ∀ z ≠ u, p z ≤ 1/6 := by
  have hne : (six n).Nonempty := Finset.univ_nonempty.product (slopes_nonempty n)
  have hN : (0:ℝ) < (slopes n).card := by exact_mod_cast (slopes_nonempty n).card_pos
  have hmem {ω : (Fin 3 × Bool) × (ℕ × ℕ × ℕ)} (hω : ω ∈ six n) : ω.2 ∈ slopes n :=
    (Finset.mem_product.mp hω).2
  let P (ω : (Fin 3 × Bool) × (ℕ × ℕ × ℕ)) : Finset Site := trail u ω.1.1 ω.1.2 n ω.2
  let v (ω : (Fin 3 × Bool) × (ℕ × ℕ × ℕ)) : Site := tip u ω.1.1 ω.1.2 n ω.2
  have hall {q : (Fin 3 × Bool) × (ℕ × ℕ × ℕ) → Prop} {A X : ℝ} (hX : 0 < X)
      (h : ∀ d, (((slopes n).filter fun ω => q (d,ω)).card : ℝ) * X ≤ A * (slopes n).card) :
      fraction (six n) q ≤ A / X := by
    refine fraction_le hne hX ?_
    have hc : ((six n).filter q).card = ∑ d, ((slopes n).filter fun ω => q (d,ω)).card := by
      simp only [Finset.card_filter, six, Finset.sum_product]
    rw [hc, six_card]
    push_cast
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun d _ => h d).trans (le_of_eq ?_)
    simp
    ring
  have hsixth {z : Site} (hzu : z ≠ u) {q : (Fin 3 × Bool) × (ℕ × ℕ × ℕ) → Prop}
      (hq : ∀ ω ∈ six n, q ω → z ∈ P ω) : fraction (six n) q ≤ 1/6 := by
    have hc : (((six n).filter q).card : ℝ) ≤ (slopes n).card := by
      rcases six_count hn hzu hq with h | ⟨d, hd⟩
      · rw [h]
        push_cast
        exact hN.le
      · exact_mod_cast hd.trans (Finset.card_filter_le _ _)
    have := fraction_le (A := 1/6) (X := 1) hne (q := q) one_pos (by
      rw [six_card]
      linarith)
    simpa using this
  exact ⟨_, _, rayLaw_of_paths hne (P := P) (v := v)
    (fun ω hω => trail_joined hn (mem_slopes.mp (hmem hω)).2.1 (mem_slopes.mp (hmem hω)).2.2)
    (fun _ _ => start_mem) (fun _ _ => tip_mem) (fun ω hω => trail_box hn (hmem hω) _ _)
    (fun ω hω => trail_length (hmem hω) _ _)
    (fun z => hall (by positivity) fun d => by convert trail_count hn u z d.1 d.2)
    (fun z => hall (by positivity) fun d => by convert tip_count hn u z d.1 d.2),
    fun z hzu => hsixth hzu fun _ _ h => h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
