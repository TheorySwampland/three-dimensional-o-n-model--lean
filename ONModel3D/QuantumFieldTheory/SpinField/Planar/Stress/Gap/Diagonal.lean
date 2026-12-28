module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Peak

/-!
# Stability of cubic closure above degree three

A failure at each slightly higher degree produces a diagonal sequence
of normalized prediction maxima. At any fixed physical radius the
exponents tend to the original degree, while every bounded range of
tests eventually lies in the controlled range.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : Tests}
    {c : Part} {p : ℝ} {q : ℕ → ℝ}

namespace Row

variable (s : ∀ i : ℕ, Row ν Q c i (q i))

theorem grows : Tendsto (fun i => (s i).n) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_id
  intro i
  exact (Nat.le_succ i).trans ((Nat.le_mul_of_pos_right _ (s i).pos).trans (s i).large)

/-- Use the maximizing radius of each row as its inverse mesh. -/
def diagonal : Local c (fun i => (s i).n) where
  X i := (s i).X
  r i := (s i).r
  admissible i := (s i).admissible
  support i := (s i).support
  shrinks K := by
    filter_upwards [eventually_ge_atTop K] with i hi
    exact (Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ i))).trans (s i).large

theorem invisible : (diagonal s).Invisible ν Q := by
  intro m d hd
  filter_upwards [eventually_ge_atTop m,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hd] with i hi hi'
  exact (s i).quiet.mono (hi.trans (Nat.le_succ i)) hi'

theorem power_limit (hq : Tendsto q atTop (𝓝 p)) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in atTop, prediction (s i).X ⌊u * (s i).n⌋₊ ≤ u ^ (-p) + d := by
  have ht : Tendsto (fun i => (⌊u * (s i).n⌋₊ : ℝ) / (s i).n) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp
      (tendsto_natCast_atTop_atTop.comp (grows s))
  have hw := (ht.rpow hq.neg (.inl hu.ne')).eventually_le_const (lt_add_of_pos_right _ hd)
  filter_upwards [(diagonal s).support_fraction hu, hw] with i hr he
  let k := ⌊u * (s i).n⌋₊
  have hk : k ≤ (s i).n :=
    (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) hu')).trans_eq (Nat.floor_natCast _)
  have hp : 0 < (k : ℝ) := by exact_mod_cast (s i).pos.trans_le hr
  apply le_trans _ he
  rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
    inv_div, le_div_iff₀ (Real.rpow_pos_of_pos hp _), mul_comm]
  exact (s i).bound k hr hk

theorem degree (hq : Tendsto q atTop (𝓝 p)) : (diagonal s).Degree p := by
  refine ⟨2, by norm_num, fun u hu hu' => ?_⟩
  simpa only [diagonal, two_mul] using
    power_limit s hq hu hu'.le (Real.rpow_pos_of_pos hu (-p))

end Row

/-- A uniform gap follows from closure at the endpoint, for the same
test families and nested-box comparison. -/
theorem ClosedAt.above (h : ClosedAt ν Q c p) (hp : 0 ≤ p)
    (hc : Construction.PredictionComparison IsBoundedObservable) :
    ∃ δ : ℝ, 0 < δ ∧ ClosedAt ν Q c (p + δ) := by
  by_contra! hf
  let a (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have ha (i) : 0 < a i := by unfold a; positivity
  let b (i : ℕ) := p + (a i + a i)
  have hb : Tendsto b atTop (𝓝 p) := by
    have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using (ht.add ht).const_add p
  have hrow (i : ℕ) : Nonempty (Row ν Q c i (b i)) := by
    refine row_of_failure hc (hf _ (ha i)) ?_ ?_ _
    · exact add_nonneg hp (add_nonneg (ha i).le (ha i).le)
    · exact add_lt_add_right (lt_add_of_pos_right _ (ha i)) p
  let s (i : ℕ) := Classical.choice (hrow i)
  have ht := h _ (Row.grows s) (Row.diagonal s) (Row.degree s hb) (Row.invisible s)
  have ht' : Tendsto (fun i => prediction (s i).X (s i).n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun i => (s i).unit.symm)
  exact zero_ne_one (tendsto_nhds_unique ht ht')

/-- In particular the reflection quotient at degree three suffices for
free-shell closure throughout a positive interval above three. -/
theorem cubic_gap (hd : Shell.Detects ν)
    (hc : Construction.PredictionComparison IsBoundedObservable)
    (h : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree 3 →
      Z.Invisible ν Q → Z.Vanishes ν) :
    ∃ δ : ℝ, 0 < δ ∧ ClosedAt ν Q c (3 + δ) :=
  (closedAt_of_mirror hd h).above (by norm_num) hc

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
