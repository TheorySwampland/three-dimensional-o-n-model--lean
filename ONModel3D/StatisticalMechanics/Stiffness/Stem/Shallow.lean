module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Flat
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Low
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The average cost of the conditional means over a positive fraction of a box of
size r exceeds a small multiple of r only with a probability below every
exponential in r. In a larger box the average of the means is of order one, and
the costs are flat, continuity/stem.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude height)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The average cost of the means over a set is at least a level. -/
def deep (β t : ℝ) (p : SpinSpace N) (S : Finset Site) : Set (SpinConfiguration N) :=
  {σ | t * S.card ≤ ∑ x ∈ S, depth β (amplitude p σ) x}

/-- High costs on a set and a large average of the means in a box give large differences. -/
theorem mul_le_sum_change {a : Site → ℝ} {h t : ℝ} {S Q : Finset Site}
    (hpos : ∀ x, height β 0 a x ∈ Set.Ioc (0:ℝ) 1) (hQ : Q.card * (h / 2) ≤ ∑ y ∈ Q, height β 0 a y)
    (hS : t * S.card ≤ ∑ x ∈ S, depth β a x) (hh : 0 ≤ h) :
    Q.card * S.card * (h / 2 * t - 1) ≤ ∑ x ∈ S, ∑ y ∈ Q, |depth β a x - depth β a y| := by
  have h1 (x : Site) : Q.card * (h / 2) * depth β a x - Q.card ≤
      ∑ y ∈ Q, |depth β a x - depth β a y| := by
    have h2 (y : Site) : height β 0 a y * depth β a x - 1 ≤ |depth β a x - depth β a y| := by
      have hy := hpos y
      have h3 : height β 0 a y * depth β a y ≤ 1 := by
        have h4 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy.1)
        rw [Real.log_inv] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hy.1.le
        rw [mul_sub, mul_inv_cancel₀ hy.1.ne'] at h5
        exact h5.trans (sub_le_self _ (by linarith only [hy.1]))
      have h6 : height β 0 a y * (depth β a x - depth β a y) ≤ |depth β a x - depth β a y| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hy.1.le).trans
          (mul_le_of_le_one_left (abs_nonneg _) hy.2)
      linarith only [h3, h6]
    have h7 : 0 ≤ depth β a x := neg_nonneg.mpr (Real.log_nonpos (hpos x).1.le (hpos x).2)
    refine le_trans ?_ (Finset.sum_le_sum fun y _ => h2 y)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hQ h7) _
  refine le_trans ?_ (Finset.sum_le_sum fun x _ => h1 x)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h8 := mul_le_mul_of_nonneg_left hS (show 0 ≤ Q.card * (h / 2) by positivity)
  linarith only [h8]

theorem measurable_depth (hβ : 0 ≤ β) (hp : ‖p‖ = 1) (x : Site) :
    Measurable fun σ : SpinConfiguration N => depth β (amplitude p σ) x :=
  (Color.measurable_height hβ 0 (unitSpin p hp) x).log.neg

theorem isShallow (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hp : ‖p‖ = 1)
    (hu : 0 < ⟪p, magnetization ν⟫_ℝ) : IsShallow β ν p := by
  intro L κ P ε hL hκ hP hε
  obtain ⟨b, hb, hlow⟩ := exists_low hβ hν (u := unitSpin p hp) hu
  change ∀ (R : ℕ), 1 ≤ R → ∀ c : Site, ν.toMeasure.real (lowSum β p ⟪p, magnetization ν⟫_ℝ
    (move c (box R))) ≤ Real.exp (-(b * R)) at hlow
  set h := ⟪p, magnetization ν⟫_ℝ with hh
  let M := max L ((P + 1) / b)
  have hM : 0 < M := hL.trans_le (le_max_left _ _)
  have hMb : P + 1 ≤ b * M := by
    have := (div_le_iff₀ hb).mp (le_max_right L ((P + 1) / b))
    linarith only [this]
  let q := κ / (27 * M ^ 3)
  have hq : 0 < q := by positivity
  obtain ⟨r₁, hr₁⟩ := (isFlat hN hβ hν hp hu).2 M P (q * h * ε / 32) hM hP (by positivity)
  refine ⟨max r₁ (max (b + 1) (max (1 / M) (4 / (h * ε)))), fun r hr c S hS hκS => ?_⟩
  have hr1 := (le_max_left _ _).trans hr
  have hr2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr3 := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr
  have hr4 := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr
  have hr0 : 0 < r := by linarith only [hb, hr2]
  have hMr : 1 ≤ M * r := by
    have := (div_le_iff₀ hM).mp hr3
    linarith only [this]
  have hhr : 4 ≤ h * ε * r := by
    have := (div_le_iff₀ (mul_pos hu hε)).mp hr4
    linarith only [this]
  set Q := move c (box ⌊M * r⌋₊) with hQ
  have hSQ : S ⊆ Q := hS.trans (ball_mono c (Nat.floor_mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)))
  set A : Set (SpinConfiguration N) := {σ | ε * r * S.card ≤ ∑ x ∈ S, depth β (amplitude p σ) x}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun x _ => measurable_depth hβ.le hp x)
  by_contra hcon
  have hPA := (not_le.mp hcon).le
  have hA0 := (Real.exp_pos _).trans_le hPA
  have hflat := hr₁ r hr1 c A hA hPA
  have hl : MeasurableSet (lowSum β p h Q) := measurableSet_lowSum hβ.le (unitSpin p hp) h Q
  have hlowA : ν.toMeasure.real (lowSum β p h Q) ≤ ν.toMeasure.real A / 2 := by
    have hR1 : 1 ≤ ⌊M * r⌋₊ := Nat.le_floor (by exact_mod_cast hMr)
    refine (hlow _ hR1 c).trans (le_trans ?_ (div_le_div_of_nonneg_right hPA zero_le_two))
    have h1 : M * r - 1 ≤ (⌊M * r⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    have h3 := mul_le_mul_of_nonneg_right hMb hr0.le
    have h4 : -(b * (⌊M * r⌋₊ : ℝ)) ≤ -(P * r) - 1 := by linarith only [h2, h3, hr2]
    refine (Real.exp_le_exp.mpr h4).trans ?_
    rw [Real.exp_sub, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_two ?_) (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (1:ℝ)]
  have hd (x y : Site) : Integrable (fun σ => |depth β (amplitude p σ) x -
      depth β (amplitude p σ) y|) ν.toMeasure :=
    ((integrable_depth hN hβ hν (u := unitSpin p hp) hu x).sub
      (integrable_depth hN hβ hν (u := unitSpin p hp) hu y)).abs
  let F (σ : SpinConfiguration N) : ℝ := ∑ x ∈ S, ∑ y ∈ Q,
    |depth β (amplitude p σ) x - depth β (amplitude p σ) y|
  have hF : Integrable F ν.toMeasure := integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun y _ => hd x y
  have hF0 (σ : SpinConfiguration N) : 0 ≤ F σ :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _
  have h1 : ∫ σ in A, F σ ∂ν.toMeasure ≤ q * h * ε / 32 * r * (Q.card:ℝ) ^ 2 * ν.toMeasure.real A := by
    have h2 : ∫ σ in A, F σ ∂ν.toMeasure = ∑ x ∈ S, ∑ y ∈ Q,
        ∫ σ in A, |depth β (amplitude p σ) x - depth β (amplitude p σ) y| ∂ν.toMeasure := by
      simp only [F]
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hd x y).integrableOn]
      exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => (hd x y).integrableOn
    have h3 : (Q.card : ℝ) = (box ⌊M * r⌋₊).card := by rw [hQ, move, Finset.card_map]
    rw [h2, h3]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSQ fun x _ _ =>
      Finset.sum_nonneg fun y _ => integral_nonneg fun σ => abs_nonneg _) hflat
  let s : ℝ := Q.card * S.card * (h * ε * r / 4)
  have hs0 : 0 ≤ s := by positivity
  have h2 : s * ν.toMeasure.real (A \ lowSum β p h Q) ≤ ∫ σ in A, F σ ∂ν.toMeasure := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const s (hA.diff hl), ← integral_indicator hA]
    refine integral_mono_ae ((integrable_const s).indicator (hA.diff hl)) (hF.indicator hA) ?_
    filter_upwards [ae_regular hN hβ hν (u := unitSpin p hp) hu, ae_height_pos hN hβ hν
      (u := unitSpin p hp) hu] with σ hσ hσ'
    by_cases hσA : σ ∈ A
    · rw [Set.indicator_of_mem hσA]
      by_cases hσl : σ ∈ lowSum β p h Q
      · rw [Set.indicator_of_notMem (s := A \ lowSum β p h Q) fun h => h.2 hσl]
        exact hF0 σ
      · rw [Set.indicator_of_mem (s := A \ lowSum β p h Q) ⟨hσA, hσl⟩]
        have h3 := mul_le_sum_change (a := amplitude p σ) (h := h) (t := ε * r) (S := S) (Q := Q)
          (fun x => ⟨hσ' x, Color.height_le_one β 0 (unitSpin p hp) σ x⟩) (not_le.mp hσl).le hσA hu.le
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h3
        linarith only [hhr]
    · rw [Set.indicator_of_notMem (s := A \ lowSum β p h Q) fun h => hσA h.1,
        Set.indicator_of_notMem hσA]
  have h3 : ν.toMeasure.real A / 2 ≤ ν.toMeasure.real (A \ lowSum β p h Q) := by
    have h4 := measureReal_mono (μ := ν.toMeasure) (show A ⊆ (A \ lowSum β p h Q) ∪ lowSum β p h Q from
      fun σ hσ => (em (σ ∈ lowSum β p h Q)).elim .inr fun h => .inl ⟨hσ, h⟩)
    have h5 := h4.trans (measureReal_union_le _ _)
    linarith only [h5, hlowA]
  have h4 : q * Q.card ≤ S.card := by
    refine le_trans ?_ hκS
    have h5 : (Q.card : ℝ) ≤ (3 * (M * r)) ^ 3 := by
      rw [hQ, ball_card]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      linarith only [hMr, Nat.floor_le (show 0 ≤ M * r by positivity)]
    refine (mul_le_mul_of_nonneg_left h5 hq.le).trans_eq ?_
    simp only [q]
    field_simp
    norm_num
  have hQ0 : (0:ℝ) < Q.card := Nat.cast_pos.mpr (ball_nonempty _ _).card_pos
  have h5 : q * h * ε / 8 * r * (Q.card:ℝ) ^ 2 * ν.toMeasure.real A ≤ s * (ν.toMeasure.real A / 2) := by
    have h6 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ Q.card * (h * ε * r / 8) * ν.toMeasure.real A
      by positivity)
    simp only [s]
    linarith only [h6]
  have h6 := (h5.trans (mul_le_mul_of_nonneg_left h3 hs0)).trans (h2.trans h1)
  have h7 : 0 < q * h * ε * r * (Q.card:ℝ) ^ 2 * ν.toMeasure.real A := by positivity
  linarith only [h6, h7]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
