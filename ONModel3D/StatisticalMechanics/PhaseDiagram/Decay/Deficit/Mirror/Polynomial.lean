module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Local

/-! Polynomial cancellation, interpolation and differences of nested projections, deficit-mirror.md, L1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {o x : Site} {d k : ℕ} {b : ℝ} {H P Q : Site → Site → ℝ}

/-- A polynomial with each degree less than `k`, restricted to `S`. -/
def PolynomialOn (k : ℕ) (S : Finset Site) (f : Site → ℝ) : Prop :=
  ∃ (E : Finset (Fin 3 → ℕ)) (a : (Fin 3 → ℕ) → ℝ), (∀ e ∈ E, ∀ c, e c < k) ∧
    ∀ y ∈ S, f y = ∑ e ∈ E, a e * ∏ c, (y c : ℝ) ^ e c

theorem High.kill_poly (h : High o d k b H) {f : Site → ℝ} (hf : PolynomialOn k (cell o d x) f) :
    ∑ y ∈ cell o d x, H x y * f y = 0 := by
  obtain ⟨E, a, he, hf⟩ := hf
  refine (sum_congr rfl fun y hy => congrArg (H x y * ·) (hf y hy)).trans ?_
  simp only [mul_sum, mul_left_comm (H x _) (a _)]
  rw [sum_comm]
  exact sum_eq_zero fun e he' => by rw [← mul_sum, h.kill x e (he e he'), mul_zero]

/-- A polynomial interpolant may be removed inside a high row. -/
theorem High.remove_poly (h : High o d k b H) (f : Site → ℝ) {p : Site → ℝ}
    (hp : PolynomialOn k (cell o d x) p) :
    ∑ y ∈ cell o d x, H x y * (f y - p y) = ∑ y ∈ cell o d x, H x y * f y := by
  simp only [mul_sub, sum_sub_distrib, h.kill_poly hp, sub_zero]

theorem Low.complement (h : Low o d k b P) :
    High o d k b fun x y => (if x = y then 1 else 0) - P x y := by
  refine ⟨⟨h.side, fun x y hxy => ?_, 1, .inr rfl, fun x y => ?_⟩, fun x e he => ?_⟩
  · by_cases h' : x = y
    · subst y
      exact mem_cell_self _ h.side _
    · rw [ite_eq_right h', zero_sub, neg_ne_zero] at hxy
      exact h.support x y hxy
  · rw [sub_right_comm, sub_self, zero_sub, abs_neg]
    exact h.bound x y
  · simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
      ite_eq_left (mem_cell_self o h.side x), h.keep x e he, sub_self]

theorem cell_subset_mul (o : Site) (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : Site) :
    cell o d x ⊆ cell o (d*n) x := by
  intro y hy
  obtain ⟨hd, hq, hp⟩ := mem_cell.1 hy
  refine mem_cell.2 ⟨Nat.mul_pos hd hn, fun c => ?_, hp⟩
  rw [Nat.cast_mul, ← Int.ediv_ediv_of_nonneg (Nat.cast_nonneg _), hq,
    Int.ediv_ediv_of_nonneg (Nat.cast_nonneg _)]

/-- Differencing two scales only requires reproduction on the smaller cells. -/
theorem Low.band (h : Low o d k b P) (h' : Low o (d*2) k b Q) :
    High o (d*2) k (9 * b) fun x y => P x y - Q x y := by
  have hsub := cell_subset_mul o d (show 1 ≤ 2 by decide)
  refine ⟨⟨h'.side, fun x y hxy => ?_, 0, .inl rfl, fun x y => ?_⟩, fun x e he => ?_⟩
  · by_contra h₁
    exact hxy (sub_eq_zero.2 ((h.toLocal.zero fun h₂ => h₁ (hsub x h₂)).trans
      (h'.toLocal.zero h₁).symm))
  · simp only [ite_self, sub_zero]
    refine (abs_sub _ _).trans ((add_le_add (h.bound x y) (h'.bound x y)).trans_eq ?_)
    have hd : (0:ℝ) < d := by exact_mod_cast h.side
    push_cast
    field_simp
    ring
  · simp only [sub_mul, sum_sub_distrib]
    rw [← h.toLocal.sum_cell (hsub x) (fun y => ∏ c, (y c : ℝ) ^ e c), h.keep x e he,
      h'.keep x e he, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
