module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Screen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! The distance to the faces of a cube and the energy of a quarter turn across
the collar, uniform-phase-diagram/center/predict.md, lines 40–50. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

/-- The distance of a point of the cube to the faces. -/
def depth (m : ℕ) (y : Site) : ℕ :=
  min (min (y 0).toNat ((m : ℤ) - 1 - y 0).toNat)
    (min (min (y 1).toNat ((m : ℤ) - 1 - y 1).toNat) (min (y 2).toNat ((m : ℤ) - 1 - y 2).toNat))

variable {m : ℕ} {y : Site}

theorem depth_lt_iff (hy : y ∈ cube m) {n : ℕ} : n ≤ depth m y ↔ y ∈ core m n := by
  rw [mem_cube] at hy
  rw [mem_core]
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  constructor
  · intro h
    have g0 : (n:ℤ) ≤ y 0 ∧ y 0 < m - n := by unfold depth at h; omega
    have g1 : (n:ℤ) ≤ y 1 ∧ y 1 < m - n := by unfold depth at h; omega
    have g2 : (n:ℤ) ≤ y 2 ∧ y 2 < m - n := by unfold depth at h; omega
    intro k
    fin_cases k
    exacts [g0, g1, g2]
  · intro h
    have g0 := h 0
    have g1 := h 1
    have g2 := h 2
    unfold depth
    omega

theorem depth_add (k : Fin 3) (hy : y ∈ cube m) (hz : y + unit k ∈ cube m) :
    depth m y ≤ depth m (y + unit k) + 1 ∧ depth m (y + unit k) ≤ depth m y + 1 := by
  have h1 := mem_core.mp ((depth_lt_iff hy).mp (le_refl (depth m y)))
  have h2 := mem_core.mp ((depth_lt_iff hz).mp (le_refl (depth m (y + unit k))))
  constructor
  · suffices h : depth m y - 1 ≤ depth m (y + unit k) by omega
    refine (depth_lt_iff hz).mpr (mem_core.mpr fun l => ?_)
    have h3 := h1 l
    have h4 := mem_cube.mp hz l
    rw [Pi.add_apply, unit_apply] at h4 ⊢
    split_ifs at h4 ⊢ <;> omega
  · suffices h : depth m (y + unit k) - 1 ≤ depth m y by omega
    refine (depth_lt_iff hy).mpr (mem_core.mpr fun l => ?_)
    have h3 := h2 l
    have h4 := mem_cube.mp hy l
    rw [Pi.add_apply, unit_apply] at h3
    split_ifs at h3 <;> omega

theorem depth_face {k : Fin 3} (hy : y ∈ cube m) (hz : y k = 0 ∨ y k = m - 1) :
    depth m y = 0 := by
  rw [mem_cube] at hy
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  unfold depth
  fin_cases k <;> simp at hz <;> omega

theorem depth_interior (hy : y ∈ cube m) (hz : y ∉ interior m) : depth m y = 0 := by
  by_contra hn
  have h := (depth_lt_iff hy (n := 1)).mp (by omega)
  apply hz
  rw [mem_core] at h
  rw [mem_interior]
  simpa using h

theorem core_subset {n : ℕ} : core m n ⊆ cube m := fun x hx => by
  rw [mem_core] at hx
  rw [mem_cube]
  exact fun k => ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩

theorem card_core (m n : ℕ) : (core m n).card = (m - 2 * n)^3 := by
  have h : ((m : ℤ) - n - n).toNat = m - 2 * n := by omega
  simp [core, Fintype.card_piFinset, h]

/-- The points near the faces. -/
theorem card_collar (m n : ℕ) :
    (((cube m).filter fun y => depth m y ≤ n).card : ℝ) ≤ 6 * (n + 1) * m^2 := by
  have he : (cube m).filter (fun y => depth m y ≤ n) = cube m \ core m (n + 1) := by
    ext y
    rw [Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_right fun hy => ?_
    rw [← depth_lt_iff hy]
    omega
  have hc := Finset.card_sdiff_add_card_eq_card (core_subset (m := m) (n := n + 1))
  rw [card_core, card_cube] at hc
  rw [he]
  have hr : ((cube m \ core m (n+1)).card : ℝ) + ((m - 2 * (n + 1) : ℕ) : ℝ)^3 = (m:ℝ)^3 := by
    exact_mod_cast hc
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  rcases le_total (2 * (n + 1)) m with h | h
  · rw [Nat.cast_sub h] at hr
    push_cast at hr
    have h2 : 2 * ((n:ℝ) + 1) ≤ m := by exact_mod_cast h
    nlinarith [mul_nonneg hm (by positivity : 0 ≤ ((n:ℝ)+1)^2), pow_nonneg (by positivity : 0 ≤ (n:ℝ)+1) 3]
  · have h2 : (m:ℝ) ≤ 2 * ((n:ℝ) + 1) := by exact_mod_cast h
    have h3 : (0:ℝ) ≤ ((m - 2 * (n + 1) : ℕ) : ℝ)^3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (m:ℝ)), mul_nonneg (sq_nonneg (m:ℝ)) hn]

section Quotient

variable {T : Type} [AddCommGroup T] {p : Site →+ T}

open Classical in
/-- The depth in the cube at a position of the quotient, extended by zero. -/
def torusDepth (p : Site →+ T) (m : ℕ) (x s : T) : ℕ :=
  if h : ∃ y ∈ cube m, x + p y = s then depth m h.choose else 0

variable (hp : Function.Surjective p) (hm : ∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k)
include hp hm

theorem torusDepth_chart (x : T) (hy : y ∈ cube m) : torusDepth p m x (x + p y) = depth m y := by
  have h : ∃ z ∈ cube m, x + p z = x + p y := ⟨y, hy, rfl⟩
  rw [torusDepth, dite_eq_left h]
  rw [(position_unique hp hm rfl h.choose_spec.1 hy h.choose_spec.2).1]

omit hp hm in
theorem torusDepth_of_notMem {x s : T} (hs : ∀ y ∈ cube m, x + p y ≠ s) :
    torusDepth p m x s = 0 := by
  rw [torusDepth, dite_eq_right]
  rintro ⟨y, hy, he⟩
  exact hs y hy he

theorem torusDepth_step (x : T) (e : T × Fin 3) :
    torusDepth p m x e.1 ≤ torusDepth p m x (target p e) + 1 ∧
      torusDepth p m x (target p e) ≤ torusDepth p m x e.1 + 1 := by
  obtain ⟨s, k⟩ := e
  have ht : target p (s, k) = s + p (unit k) := rfl
  rw [ht]
  by_cases h1 : ∃ y ∈ cube m, x + p y = s
  · obtain ⟨y, hy, rfl⟩ := h1
    rw [torusDepth_chart hp hm x hy]
    by_cases h2 : y + unit k ∈ cube m
    · rw [add_assoc, ← map_add, torusDepth_chart hp hm x h2]
      exact depth_add k hy h2
    · have hk : y k = m - 1 := by
        rw [mem_cube] at hy h2
        by_contra hn
        apply h2
        intro l
        rw [Pi.add_apply, unit_apply]
        have := hy l
        split_ifs with hl
        · subst hl
          omega
        · omega
      rw [depth_face hy (Or.inr hk)]
      refine ⟨Nat.zero_le _, ?_⟩
      by_cases h3 : ∃ z ∈ cube m, x + p z = x + p y + p (unit k)
      · obtain ⟨z, hz, he⟩ := h3
        rw [← he, torusDepth_chart hp hm x hz, depth_face hz (k := k) (Or.inl ?_)]
        · omega
        · have hr := congrFun (congrArg (residue p m) he) k
          rw [residue_add hp hm, residue_add hp hm, residue_add hp hm, add_assoc,
            add_right_inj, ← Int.cast_add, hk, unit_apply, ite_eq_left rfl] at hr
          have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hr
          have hz' := mem_cube.mp hz k
          have h5 : (m : ℤ) ∣ z k := by
            have h6 : (m:ℤ) - 1 + 1 - z k = m - z k := by ring
            rw [h6] at hd
            exact (Int.dvd_iff_dvd_of_dvd_sub hd).mp dvd_rfl
          exact Int.eq_zero_of_dvd_of_nonneg_of_lt hz'.1 hz'.2 h5
      · rw [torusDepth_of_notMem fun z hz he => h3 ⟨z, hz, he⟩]
        omega
  · rw [torusDepth_of_notMem fun z hz he => h1 ⟨z, hz, he⟩]
    refine ⟨Nat.zero_le _, ?_⟩
    by_cases h3 : ∃ z ∈ cube m, x + p z = s + p (unit k)
    · obtain ⟨z, hz, he⟩ := h3
      rw [← he, torusDepth_chart hp hm x hz, depth_face hz (k := k) (Or.inl ?_)]
      · omega
      by_contra hn
      apply h1
      refine ⟨z - unit k, ?_, by rw [map_sub, ← add_sub_assoc, he, add_sub_cancel_right]⟩
      rw [mem_cube] at hz ⊢
      intro l
      rw [Pi.sub_apply, unit_apply]
      have := hz l
      split_ifs with hl
      · subst hl
        omega
      · omega
    · rw [torusDepth_of_notMem fun z hz he => h3 ⟨z, hz, he⟩]
      omega

end Quotient

/-- The energy of the quarter turn across the collar of one cube. -/
theorem tent_energy_le {c : ℕ} (hc : 0 < c) :
    (∑ b : ↥(touch m), (tent c (depth m (left m b)) - tent c (depth m (right m b)))^2) ≤
      72 * (m : ℝ)^2 / c := by
  classical
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  let S := (cube m).filter fun y => depth m y ≤ 2 * c + 1
  have hstep (b : ↥(touch m)) : (tent c (depth m (left m b)) - tent c (depth m (right m b)))^2 ≤
      if b.val.1 ∈ S then 1 / (c:ℝ)^2 else 0 := by
    have hd := depth_add b.val.2 (left_mem b) (right_mem b)
    split_ifs with hs
    · have h := tent_step hc hd.1 hd.2
      calc (tent c (depth m (left m b)) - tent c (depth m (right m b)))^2 =
            |tent c (depth m b.val.1) - tent c (depth m (b.val.1 + unit b.val.2))|^2 :=
              (sq_abs _).symm
        _ ≤ (1 / (c:ℝ))^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = 1 / (c:ℝ)^2 := by rw [div_pow, one_pow]
    · have h1 : 2 * c + 1 < depth m b.val.1 := by
        by_contra hn
        exact hs (Finset.mem_filter.mpr ⟨left_mem b, not_lt.mp hn⟩)
      have e1 : tent c (depth m (left m b)) = 0 := tent_far h1.le
      have e2 : tent c (depth m (right m b)) = 0 := tent_far (by
        change 2 * c + 1 ≤ depth m (b.val.1 + unit b.val.2)
        omega)
      rw [e1, e2, sub_zero, sq, mul_zero]
  refine (Finset.sum_le_sum fun b _ => hstep b).trans ?_
  rw [Finset.sum_coe_sort (touch m) fun e => if e.1 ∈ S then 1 / (c:ℝ)^2 else 0,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((touch m).filter fun e => e.1 ∈ S).card : ℝ) ≤ 3 * S.card := by
    have hs : ((touch m).filter fun e => e.1 ∈ S) ⊆ S ×ˢ (Finset.univ : Finset (Fin 3)) :=
      fun e he => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2, Finset.mem_univ _⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at h
    exact_mod_cast h
  have hS := card_collar m (2 * c + 1)
  push_cast at hS
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hb : (S.card : ℝ) ≤ 24 * c * m^2 := by
    refine hS.trans ?_
    nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hc1)]
  calc (((touch m).filter fun e => e.1 ∈ S).card : ℝ) * (1 / (c:ℝ)^2) ≤
        (3 * (24 * c * m^2)) * (1 / (c:ℝ)^2) :=
          mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) (by positivity)
    _ = 72 * (m:ℝ)^2 / c := by
      field_simp
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
