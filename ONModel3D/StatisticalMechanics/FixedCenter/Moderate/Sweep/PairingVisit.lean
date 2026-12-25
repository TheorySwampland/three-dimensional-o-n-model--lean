module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PairingTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The pairing of the estimator of one visit with the steps of the scheme, moderate.md, section 四,
paragraph 配对. Only the two steps which read the visited coordinate contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

namespace Visit

variable {I C : Type} {n m : ℕ} {V : Visit I C n m} [Fintype I] [DecidableEq I] [DecidableEq C]
  {D : Data I C} {K : ℝ}

/-- The pairing of the estimator of the visit `i` with the step `j`. -/
def pairing (V : Visit I C n m) (D : Data I C) (w w' : (Fin n → Bool) → Step n m → Table I C → ℝ)
    (i : Fin n) (j : Step n m) (ω : Fin n → Bool) : ℝ :=
  ∫ z, V.guess ω i z * D.flux ((V.scheme ω).coord j) (w ω j) (w' ω j) z ∂D.law

/-- The fields of a family of schemes do not anticipate the coins. -/
def Causal (V : Visit I C n m) (w w' : (Fin n → Bool) → Step n m → Table I C → ℝ) : Prop :=
  ∀ ω ω' j, (∀ i ≤ j, (V.scheme ω).act i = (V.scheme ω').act i) →
    w ω j = w ω' j ∧ w' ω j = w' ω' j

namespace Valid

variable {w w' w'' : (Fin n → Bool) → Step n m → Table I C → ℝ}

/-- All other steps have pairing zero, after the average over the coin of the visit. -/
theorem sum_pairing (hD : D.Valid) (hV : V.Valid D K)
    (hw : ∀ ω, Admissible (V.scheme ω) (w ω) (w' ω) (w'' ω)) (hc : V.Causal w w') (i : Fin n)
    (j : Step n m) (hj : j ≠ slot 0 i 0 ∧ j ≠ slot 1 i 0) :
    ∑ ω, V.chance ω * V.pairing D w w' i j ω = 0 := by
  induction j using slot_cases with | h r j k
  by_cases hr : r = 0 → i ≤ j
  · refine Finset.sum_eq_zero fun ω _ => ?_
    have hn : (V.site i, V.axes 0) ≠ (V.scheme ω).coord (slot r j k) := by
      rw [coord_slot]
      intro h
      obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
      obtain rfl := hV.axes_bijective.1 h'
      fin_cases r
      · obtain rfl := hV.site_injective h
        exact hj.1 rfl
      · obtain rfl := hV.site_injective h
        exact hj.2 rfl
      · exact hV.site_ne_rest _ _ h
    rw [pairing, hV.pair_late hD hr ((hw ω).smooth _) ((hw ω).vanish _)]
    simp [hn]
  · obtain ⟨rfl, hij⟩ : r = 0 ∧ j < i := by simpa using hr
    rw [V.sum_chance i]
    refine Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ ?_
    have e (b) := hc (Function.update ω i b) ω (slot 0 j k) (hV.act_congr hij k ω b)
    have hs := (hw ω).smooth (slot 0 j k)
    have hf := hD.tame_flux (κ := (V.scheme ω).coord (slot 0 j k)) hs.tame hs.tame'
    have t (b) := ((hV.tame_guess (Function.update ω i b) i).mul hf).integrable hD
    have hY : Smooth ((V.scheme ω).coord (slot 0 j k)) (fun z => V.height i z ^ 2) fun _ => 0 := by
      refine .still ((tame_height i).pow 2) fun z t => ?_
      rw [height, height, Function.update_of_ne]
      rw [coord_slot]
      exact fun h => hij.ne (hV.site_injective (Prod.ext_iff.1 h).1).symm
    have h := hD.pair hY hs
    simp only [mul_zero, integral_zero] at h
    simp only [pairing, (e _).1, (e _).2]
    refine Eq.trans ?_ h
    rw [← integral_const_mul, ← integral_const_mul]
    refine (integral_add ((t true).const_mul _) ((t false).const_mul _)).symm.trans
      (integral_congr_ae (.of_forall fun z => ?_))
    simp only [← hV.guess_mean ω i z, coord_slot]
    ring

theorem cost_nonneg (hD : D.Valid) (κ : I × C) (w w' : Table I C → ℝ) :
    0 ≤ ∫ z, D.cost κ w w' z ∂D.law :=
  integral_nonneg fun z => add_nonneg (mul_nonneg (hD.two_nonneg _ _ z) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (hD.field_nonneg _) (hD.mag_nonneg _ z)) (sq_nonneg _))

/-- The two readings of the visited coordinate. -/
theorem pairing_le (hD : D.Valid) (hV : V.Valid D K) {ω : Fin n → Bool}
    (hw : Admissible (V.scheme ω) (w ω) (w' ω) (w'' ω)) (i : Fin n) :
    V.pairing D w w' i (slot 0 i 0) ω + V.pairing D w w' i (slot 1 i 0) ω ≤
      16 * K / V.p ^ 2 * (if ω i then ∫ z, V.share ω i z ^ 2 ∂D.law else 0) +
        4 / V.h * ∫ z, (V.d i ω z ^ 2 * V.share ω i z +
          V.x i ω z * (1 - V.x i ω z * V.share ω i z)) ∂D.law +
        1 / 4 * (∫ z, D.cost ((V.scheme ω).coord (slot 0 i 0))
            (w ω (slot 0 i 0)) (w' ω (slot 0 i 0)) z ∂D.law +
          ∫ z, D.cost ((V.scheme ω).coord (slot 1 i 0))
            (w ω (slot 1 i 0)) (w' ω (slot 1 i 0)) z ∂D.law) := by
  have c0 : (V.scheme ω).coord (slot 0 i 0) = (V.site i, V.axes 0) := rfl
  have c1 : (V.scheme ω).coord (slot 1 i 0) = (V.site i, V.axes 0) := rfl
  have s0 := hw.smooth (slot 0 i 0)
  have s1 := hw.smooth (slot 1 i 0)
  have v0 := hw.vanish (slot 0 i 0)
  have v1 := hw.vanish (slot 1 i 0)
  have p0 := hV.pair_late hD (fun _ => le_rfl) s0 v0
  have p1 := hV.pair_late hD (fun _ => le_rfl) s1 v1
  simp only [c0, c1, ite_true, one_mul] at p0 p1 s0 s1
  simp only [pairing, c0, c1, p0, p1]
  have b1 := hV.second_le hD s1.tame s1.tame' fun z hz => (v1 z (by simpa [act_slot] using hz)).1
  have ts := hV.tame_share ω i
  have td := hV.tame_d ω i
  have tx := hV.tame_x ω i
  have t1 : Tame fun z => V.d i ω z ^ 2 * V.share ω i z := by tame_table
  have t2 : Tame fun z => V.x i ω z * (1 - V.x i ω z * V.share ω i z) := by tame_table
  rw [integral_add (t1.integrable hD) (t2.integrable hD)]
  have v0' (z) (hz : z ∉ V.pick ω i) := v0 z (by simpa [act_slot] using hz)
  by_cases hi : ω i = true
  · have b0 := hV.first_le hD hi s0 (hw.smooth' (slot 0 i 0)) v0' fun z z' h hy =>
      hw.known _ z z' fun κ hκ => by
        rcases Finset.mem_insert.1 hκ with rfl | hκ
        · exact hy
        · exact h _ (hV.mem_past hκ) _
    simp only [hi, ite_true, zero_mul, zero_add] at b1 ⊢
    linarith
  · have hz (z) : w ω (slot 0 i 0) z = 0 := (v0' z fun h => hi h.2).1
    have b0 := cost_nonneg hD (V.site i, V.axes 0) (w ω (slot 0 i 0)) (w' ω (slot 0 i 0))
    simp only [hi, Bool.false_eq_true, ite_false, one_mul] at b1 ⊢
    rw [integral_add (t1.integrable hD) (t2.integrable hD)] at b1
    simp only [hz, mul_zero, zero_mul, integral_zero]
    linarith

/-- The cost of a visit pays both bounds. -/
theorem visit_le (hD : D.Valid) (hV : V.Valid D K) (hK : 0 ≤ K) (ω : Fin n → Bool) (i : Fin n) :
    16 * K / V.p * ∫ z, V.share ω i z ^ 2 ∂D.law +
        4 / V.h * ∫ z, (V.d i ω z ^ 2 * V.share ω i z +
          V.x i ω z * (1 - V.x i ω z * V.share ω i z)) ∂D.law ≤
      16 * (K + 1) * ∫ z, Moderate.cost V.h V.p V.l (V.x i ω z) (V.d i ω z) ∂D.law := by
  have ts := hV.tame_share ω i
  have td := hV.tame_d ω i
  have tx := hV.tame_x ω i
  have hp := hV.p_pos
  have hh := hV.h_pos
  have e : (fun z => Moderate.cost V.h V.p V.l (V.x i ω z) (V.d i ω z)) = fun z =>
      1 / V.p * V.share ω i z ^ 2 + 1 / V.h * (V.d i ω z ^ 2 * V.share ω i z) +
        1 / V.p * (V.x i ω z * V.share ω i z) +
          1 / V.h * (V.x i ω z * (1 - V.x i ω z * V.share ω i z)) := by
    funext z
    rcases hV.share_cases ω i z with ⟨hl, hx, h⟩ | ⟨hl, h⟩ <;>
      simp only [Moderate.cost, hl, ite_true, ite_false, h]
    · field_simp
      ring
    · ring
  have t1 : Tame fun z => V.share ω i z ^ 2 := by tame_table
  have t2 : Tame fun z => V.d i ω z ^ 2 * V.share ω i z +
      V.x i ω z * (1 - V.x i ω z * V.share ω i z) := by tame_table
  have t3 : Tame fun z => 1 / V.p * V.share ω i z ^ 2 + 1 / V.h * (V.d i ω z ^ 2 * V.share ω i z) +
        1 / V.p * (V.x i ω z * V.share ω i z) +
          1 / V.h * (V.x i ω z * (1 - V.x i ω z * V.share ω i z)) := by tame_table
  rw [e, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((t1.const_mul _).integrable hD) ((t2.const_mul _).integrable hD)]
  refine integral_mono (((t1.const_mul _).add (t2.const_mul _)).integrable hD)
    ((t3.const_mul _).integrable hD) fun z => ?_
  have hx := hV.x_nonneg i ω z
  obtain ⟨hs, h0, h1⟩ : 0 ≤ V.share ω i z ∧ 0 ≤ V.x i ω z * V.share ω i z ∧
      0 ≤ 1 - V.x i ω z * V.share ω i z := by
    rcases hV.share_cases ω i z with ⟨-, h, h'⟩ | ⟨-, h'⟩ <;> rw [h']
    · rw [mul_inv_cancel₀ h.ne']
      exact ⟨(inv_pos.2 h).le, zero_le_one, (sub_self _).ge⟩
    · simp
  have a1 : 0 ≤ V.share ω i z ^ 2 / V.p := by positivity
  have a2 : 0 ≤ V.d i ω z ^ 2 * V.share ω i z / V.h := by positivity
  have a3 : 0 ≤ V.x i ω z * V.share ω i z / V.p := by positivity
  have a4 : 0 ≤ V.x i ω z * (1 - V.x i ω z * V.share ω i z) / V.h := by positivity
  have k2 := mul_nonneg hK a2
  have k3 := mul_nonneg hK a3
  have k4 := mul_nonneg hK a4
  have e1 : 16 * K / V.p * V.share ω i z ^ 2 + 4 / V.h * (V.d i ω z ^ 2 * V.share ω i z +
      V.x i ω z * (1 - V.x i ω z * V.share ω i z)) = 16 * (K * (V.share ω i z ^ 2 / V.p)) +
        4 * (V.d i ω z ^ 2 * V.share ω i z / V.h) +
          4 * (V.x i ω z * (1 - V.x i ω z * V.share ω i z) / V.h) := by ring
  have e2 : 16 * (K + 1) * (1 / V.p * V.share ω i z ^ 2 +
      1 / V.h * (V.d i ω z ^ 2 * V.share ω i z) + 1 / V.p * (V.x i ω z * V.share ω i z) +
        1 / V.h * (V.x i ω z * (1 - V.x i ω z * V.share ω i z))) =
      16 * (K + 1) * (V.share ω i z ^ 2 / V.p + V.d i ω z ^ 2 * V.share ω i z / V.h +
        V.x i ω z * V.share ω i z / V.p +
          V.x i ω z * (1 - V.x i ω z * V.share ω i z) / V.h) := by ring
  simp only [e1, e2]
  linarith

end Valid

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
