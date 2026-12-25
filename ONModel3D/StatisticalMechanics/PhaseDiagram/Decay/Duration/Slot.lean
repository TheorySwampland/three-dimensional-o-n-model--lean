module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! A table of windows is linear and monotone in each negative window, and the
rows of summable/group.md (2) in terms of single sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- All tables of nonnegative windows are nonnegative. -/
def Positive (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ P M : Multiset Window, (∀ v ∈ P, 0 ≤ v) → (∀ v ∈ M, 0 ≤ v) → 0 ≤ windowed i j ν P M

theorem window_add (v w : Window) (σ : SpinConfiguration N) :
    window i j (v + w) σ = window i j v σ + window i j w σ :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

theorem window_smul (r : ℝ) (w : Window) (σ : SpinConfiguration N) :
    window i j (r • w) σ = r * window i j w σ := by
  unfold window
  rw [Finsupp.sum_smul_index' fun _ => by simp, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_eq_mul]; push_cast; ring

theorem integrable_spread (P M : Multiset Window) : Integrable (spread i j P M) ν.toMeasure :=
  (continuous_spread i j P M).integrable_of_hasCompactSupport (.of_compactSpace _)

@[simp] theorem windowed_zero : windowed i j ν 0 0 = 1 := by simp [windowed, spread]

theorem spread_cons (P M : Multiset Window) (v : Window) (σ : SpinConfiguration N) :
    spread i j P (v ::ₘ M) σ = starRingEnd ℂ (window i j v σ) * spread i j P M σ := by
  rw [spread, spread, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- A table as a linear function of one negative window. -/
def slot (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P M : Multiset Window) :
    Window →ₗ[ℝ] ℝ where
  toFun v := windowed i j ν P (v ::ₘ M)
  map_add' v w := by
    have he : spread (N := N) i j P ((v + w) ::ₘ M) =
        fun σ => spread i j P (v ::ₘ M) σ + spread i j P (w ::ₘ M) σ := by
      funext σ
      rw [spread_cons, spread_cons, spread_cons, window_add, map_add]
      ring
    rw [windowed, he, integral_add (integrable_spread _ _) (integrable_spread _ _), Complex.add_re]
    rfl
  map_smul' r v := by
    have he : spread (N := N) i j P ((r • v) ::ₘ M) =
        fun σ => (r : ℂ) * spread i j P (v ::ₘ M) σ := by
      funext σ
      rw [spread_cons, spread_cons, window_smul, map_mul, Complex.conj_ofReal]
      ring
    rw [windowed, he, integral_const_mul, Complex.re_ofReal_mul]
    rfl

theorem slot_apply (P M : Multiset Window) (v : Window) :
    slot i j ν P M v = windowed i j ν P (v ::ₘ M) := rfl

theorem slot_mono (hpos : Positive i j ν) {P M : Multiset Window} (hP : ∀ v ∈ P, 0 ≤ v)
    (hM : ∀ v ∈ M, 0 ≤ v) {v w : Window} (h : v ≤ w) :
    windowed i j ν P (v ::ₘ M) ≤ windowed i j ν P (w ::ₘ M) := by
  have hd : 0 ≤ slot i j ν P M (w - v) := by
    refine hpos P _ hP fun u hu => ?_
    rcases Multiset.mem_cons.mp hu with rfl | hu
    · exact sub_nonneg.mpr h
    · exact hM u hu
  rw [map_sub] at hd
  exact sub_nonneg.mp hd

/-- Several negative windows are replaced by one common larger window. -/
theorem replace_le (hpos : Positive i j ν) {P : Multiset Window} (hP : ∀ v ∈ P, 0 ≤ v)
    {U : Window} (hU : 0 ≤ U) (Y : Multiset Window) (hY : ∀ v ∈ Y, 0 ≤ v ∧ v ≤ U) :
    ∀ M : Multiset Window, (∀ v ∈ M, 0 ≤ v) →
      windowed i j ν P (Y + M) ≤ windowed i j ν P (Multiset.replicate Y.card U + M) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons v Y ih =>
    intro M hM
    have hv := hY v (Multiset.mem_cons_self _ _)
    have hY' : ∀ u ∈ Y, 0 ≤ u ∧ u ≤ U := fun u hu => hY u (Multiset.mem_cons_of_mem hu)
    rw [Multiset.cons_add]
    refine (slot_mono hpos hP (fun u hu => ?_) hv.2).trans ?_
    · rcases Multiset.mem_add.mp hu with hu | hu
      · exact (hY' u hu).1
      · exact hM u hu
    rw [← Multiset.add_cons, Multiset.card_cons, Multiset.replicate_succ, Multiset.cons_add,
      ← Multiset.add_cons]
    refine ih hY' _ fun u hu => ?_
    rcases Multiset.mem_cons.mp hu with rfl | hu
    · exact hU
    · exact hM u hu

/-- A common factor of several negative windows. -/
theorem windowed_smul (P M : Multiset Window) (r : ℝ) (Y : Multiset Window) :
    windowed i j ν P (Y.map (r • ·) + M) = r ^ Y.card * windowed i j ν P (Y + M) := by
  induction Y using Multiset.induction_on generalizing M with
  | empty => simp
  | cons v Y ih =>
    rw [Multiset.map_cons, Multiset.cons_add, ← slot_apply, map_smul, slot_apply, smul_eq_mul,
      ← Multiset.add_cons, ih, Multiset.card_cons, pow_succ', mul_assoc, Multiset.cons_add,
      Multiset.add_cons]

theorem slot_sum (P M : Multiset Window) (r : ℝ) (Y : Multiset Site) :
    windowed i j ν P ((r • (Y.map unit).sum) ::ₘ M) =
      (Y.map fun y => r * windowed i j ν P (unit y ::ₘ M)).sum := by
  rw [← slot_apply, map_smul, map_multiset_sum, Multiset.map_map, smul_eq_mul,
    ← Multiset.sum_map_mul_left]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
