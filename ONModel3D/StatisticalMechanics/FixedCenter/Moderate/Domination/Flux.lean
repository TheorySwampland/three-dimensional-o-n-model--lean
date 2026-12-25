module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Torus

/-! Linear functionals of a site function which are sums over the edges of the torus of
its differences. Translations along the coordinate directions give such functionals,
section 3, item 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open PhaseDiagram StatMech.FrontierA

variable {k : ℕ} {r s : ℝ} {L M : (DyadicTorus k → ℝ) → ℝ}

/-- The sum of the edge differences of `u` against a table. -/
def flux (g : DyadicTorus k × Fin 3 → ℝ) (u : DyadicTorus k → ℝ) : ℝ :=
  ∑ e, g e * (u e.1 - u (Large.target (dyadicProjection k) e))

/-- The functional is given by a table whose norm is at most `r`. -/
def Carried (r : ℝ) (L : (DyadicTorus k → ℝ) → ℝ) : Prop :=
  ∃ g, (∀ u, L u = flux g u) ∧ ∑ e, g e ^ 2 ≤ r ^ 2

theorem Carried.mono (h : Carried r L) (hr : 0 ≤ r) (hs : r ≤ s) : Carried s L := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, h1, h2.trans (pow_le_pow_left₀ hr hs 2)⟩

theorem Carried.congr (h : Carried r L) (hM : ∀ u, M u = L u) : Carried r M := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, fun u => (hM u).trans (h1 u), h2⟩

theorem carried_zero : Carried (k := k) 0 fun _ => 0 := ⟨0, fun u => by simp [flux], by simp⟩

theorem Carried.add (h : Carried r L) (hr : 0 ≤ r) (h' : Carried s M) (hs : 0 ≤ s) :
    Carried (r + s) fun u => L u + M u := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h3, h4⟩ := h'
  refine ⟨g + g', fun u => ?_, ?_⟩
  · dsimp only
    rw [h1, h3, flux, flux, flux, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [Pi.add_apply, add_mul]
  · have h5 : (∑ e, g e * g' e) ^ 2 ≤ (r * s) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [mul_pow]
      exact mul_le_mul h2 h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg r)
    have h6 := (abs_le_of_sq_le_sq h5 (mul_nonneg hr hs))
    have h7 := (le_abs_self _).trans h6
    have h8 : ∑ e, (g + g') e ^ 2 = ∑ e, g e ^ 2 + 2 * ∑ e, g e * g' e + ∑ e, g' e ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [Pi.add_apply]; ring
    rw [h8]
    linarith

theorem Carried.const_mul (h : Carried r L) (c : ℝ) :
    Carried (c * r) fun u => c * L u := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨fun e => c * g e, fun u => ?_, ?_⟩
  · dsimp only
    rw [h1, flux, flux, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  · simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg c)

theorem Carried.sum {I : Type} (S : Finset I) {L : I → (DyadicTorus k → ℝ) → ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ S, Carried r (L i)) : Carried (S.card * r) fun u => ∑ i ∈ S, L i u := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using carried_zero (k := k)
  | insert i S hi ih =>
    have h1 := (h i (Finset.mem_insert_self i S)).add hr
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (by positivity)
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    rw [add_one_mul, add_comm]
    exact h1.congr fun u => Finset.sum_insert hi

/-- The mean of finitely many functionals. -/
theorem Carried.mean {I : Type} [Fintype I] [Nonempty I] {L : I → (DyadicTorus k → ℝ) → ℝ}
    (hr : 0 ≤ r) (h : ∀ i, Carried r (L i)) :
    Carried r fun u => (Fintype.card I : ℝ)⁻¹ * ∑ i, L i u := by
  have h1 := (Carried.sum Finset.univ hr fun i _ => h i).const_mul
    (Fintype.card I : ℝ)⁻¹
  have h0 : (Fintype.card I : ℝ) ≠ 0 := by simp
  rwa [Finset.card_univ, inv_mul_cancel_left₀ h0] at h1

/-- The norm of a site function. -/
def size (w : DyadicTorus k → ℝ) : ℝ := √(∑ x, w x ^ 2)

theorem size_nonneg (w : DyadicTorus k → ℝ) : 0 ≤ size w := Real.sqrt_nonneg _

theorem size_sq (w : DyadicTorus k → ℝ) : size w ^ 2 = ∑ x, w x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sum_translate (f : DyadicTorus k → ℝ) (a : DyadicTorus k) :
    ∑ x, f (x + a) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight a) f

/-- One step along a coordinate direction, read after a translation. -/
theorem carried_step (w : DyadicTorus k → ℝ) (a : DyadicTorus k) (i : Fin 3) :
    Carried (size w) fun u => ∑ x, w x * (u (x + a) - u (x + a + isingTorusStep i)) := by
  refine ⟨fun e => if e.2 = i then w (e.1 - a) else 0, fun u => ?_, ?_⟩
  · rw [flux, Fintype.sum_prod_type, ← sum_translate _ a]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [target_eq]
  · rw [size_sq, Fintype.sum_prod_type, ← sum_translate _ a]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

/-- A path of `m` steps along a coordinate direction, read after a translation. -/
theorem carried_path (w : DyadicTorus k → ℝ) (a : DyadicTorus k) (i : Fin 3) (m : ℕ) :
    Carried (m * size w) fun u => ∑ x, w x * (u (x + a) - u (x + a + m • isingTorusStep i)) := by
  induction m with
  | zero => simpa using carried_zero (k := k)
  | succ m ih =>
    have h := ih.add (mul_nonneg (Nat.cast_nonneg m) (size_nonneg w))
      (carried_step w (a + m • isingTorusStep i) i) (size_nonneg w)
    push_cast
    rw [add_one_mul]
    refine h.congr fun u => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [succ_nsmul, add_assoc]
    ring

/-- The site with natural coordinates. -/
def cell (k : ℕ) (v : Fin 3 → ℕ) : DyadicTorus k := fun i => (v i : ZMod (2^(k+2)))

theorem cell_eq (v : Fin 3 → ℕ) : cell k v = v 0 • isingTorusStep 0 + v 1 • isingTorusStep 1 +
    v 2 • isingTorusStep 2 := by
  funext i
  fin_cases i <;> simp [cell, isingTorusStep]

/-- A translation whose coordinates are at most `R`. -/
theorem carried_shift (w : DyadicTorus k → ℝ) {v : Fin 3 → ℕ} {R : ℕ} (hv : ∀ i, v i ≤ R) :
    Carried (3 * R * size w) fun u => ∑ x, w x * (u x - u (x + cell k v)) := by
  have hw := size_nonneg w
  have hp (a : DyadicTorus k) (i : Fin 3) := (carried_path w a i (v i)).mono (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv i)) hw)
  have h := ((hp 0 0).add (by positivity) (hp (v 0 • isingTorusStep 0) 1) (by positivity)).add
    (by positivity) (hp (v 0 • isingTorusStep 0 + v 1 • isingTorusStep 1) 2) (by positivity)
  rw [show 3 * (R:ℝ) * size w = R * size w + R * size w + R * size w by ring]
  refine h.congr fun u => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [cell_eq, add_zero, ← add_assoc]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
