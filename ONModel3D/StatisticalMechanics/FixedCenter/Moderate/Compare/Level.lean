module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Attach
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The magnetization of a pendant and its anisotropies on the dyadic torus,
research/critical-state/work/moderate.md, section 1, item 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (mean_mono mean_const_mul mean_sub mean_add mean_const mean_le)

variable {N : ℕ+} {β s h : ℝ} {a b c : Fin N}

/-- The steps of the dyadic torus are nonzero. -/
theorem dyadic_step_ne_zero (k : ℕ) (i : Fin 3) : dyadicProjection k (Pi.single i 1) ≠ 0 := by
  have h2 : 1 < 2 ^ (k + 2) := Nat.one_lt_two_pow (by omega)
  have : Fact (1 < 2 ^ (k + 2)) := ⟨h2⟩
  rw [dyadicProjection_step]
  intro h
  have h1 := congrFun h i
  rw [Pi.single_eq_same, Pi.zero_apply] at h1
  exact one_ne_zero h1

theorem continuous_dyadic (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) :
    Continuous (dyadicAction β a b k s h) := continuous_pendant β _ a b s h

/-- The constant of the lower bound for the magnetization. -/
def rise (N : ℕ+) : ℝ := Real.exp (-6) / (N : ℕ)

theorem rise_pos (N : ℕ+) : 0 < rise N :=
  div_pos (Real.exp_pos _) (Nat.cast_pos.mpr N.pos)

variable (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hh : 0 ≤ h) (k : ℕ)
include hab hβ hs hh

theorem level_nonneg : 0 ≤ level β a b k s h :=
  pendant_first_nonneg hab hβ hs hh (dyadicProjection k) (.inr 0)

omit hab hβ hs hh in
theorem level_le_one (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) : level β a b k s h ≤ 1 :=
  mean_le (continuous_dyadic β a b k s h) (continuous_coord _ a) fun σ =>
    (abs_le.mp (abs_coordinate_le (σ (.inr 0)) a)).2

/-- The magnetization is at least a constant times the field. -/
theorem level_ge (hs1 : s ≤ 1) (hh1 : h ≤ 1) : rise N * h ≤ level β a b k s h := by
  classical
  let H := dyadicAction β a b k s h
  have hH : Continuous H := continuous_dyadic β a b k s h
  have h1 := pendant_ward hab hβ hs hh (dyadicProjection k) (.inr 0)
  have h2 := Finset.single_le_sum (f := fun y : DyadicTorus k => mean H fun σ =>
      (σ (.inr 0)).val b * (σ (.inr y)).val b)
    (fun y _ => pendant_empty_nonneg hab hβ hs hh (dyadicProjection k) (.inr 0) (.inr y))
    (Finset.mem_univ 0)
  have hc : Continuous fun _ : Vertex (DyadicTorus k) → Spin N => (1:ℝ) := continuous_const
  have h3 : mean H (fun σ => (σ (.inr 0)).val b * (σ (.inr 0)).val b) =
      mean H fun σ => leaf a b s h (fun t => t.val b ^ 2) (σ (.inl 0)) := by
    refine (congrArg _ (funext fun σ => (sq _).symm)).trans ?_
    have h := mean_leaf (a := a) (b := b) β (dyadicProjection k) s h
      (f := fun t => t.val b ^ 2) ((continuous_coordinate b).pow 2) (x := 0) hc fun _ _ => rfl
    simp only [one_mul] at h
    exact h
  have h4 : rise N ≤ mean H fun σ => leaf a b s h (fun t => t.val b ^ 2) (σ (.inl 0)) := by
    rw [← mean_const hH (rise N)]
    exact mean_mono hH continuous_const ((continuous_leaf s h ((continuous_coordinate b).pow 2)).comp
      (continuous_apply _)) fun σ => leaf_sq_ge hab hs hs1 hh hh1 b _
  rw [← h3] at h4
  have h5 := mul_le_mul_of_nonneg_left (h4.trans h2) hh
  rw [mul_comm]
  exact h5.trans_eq h1

/-- The fourth power of the magnetization is at most the anisotropy in the plane. -/
theorem level_pow_four_le : level β a b k s h ^ 4 ≤ mean (dyadicAction β a b k s h) fun σ =>
    (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2 :=
  pendant_pow_four_le hab hβ hs hh (dyadicProjection k) (.inr 0)

/-- The anisotropy in the plane is at most the square of the magnetization. -/
theorem planar_le_level_sq : mean (dyadicAction β a b k s h) (fun σ =>
    (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2) ≤ level β a b k s h ^ 2 :=
  pendant_split_le hab hβ hs hh (dyadicProjection k) (.inr 0)

theorem empty_ge_outer (hca : c ≠ a) (hcb : c ≠ b) : 0 ≤ mean (dyadicAction β a b k s h) fun σ =>
    (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2 := by
  rw [mean_sub _ (F := fun σ => (σ (.inr 0)).val b ^ 2) (G := fun σ => (σ (.inr 0)).val c ^ 2)
    ((continuous_coord _ b).pow 2) ((continuous_coord _ c).pow 2) (continuous_dyadic β a b k s h)]
  exact sub_nonneg.mpr (pendant_outer_le hab hβ hs hh (dyadicProjection k) hca hcb (.inr 0))

omit hab hβ hs hh in
theorem excess_eq (β s h : ℝ) (a b c : Fin N) (k : ℕ) : excess β a b c k s h =
    mean (dyadicAction β a b k s h) (fun σ => (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2) +
      2 * mean (dyadicAction β a b k s h) fun σ =>
        (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2 := by
  have hc (k' : Fin N) := (continuous_coord (N := N) (I := Vertex (DyadicTorus k)) (.inr 0) k').pow 2
  rw [← mean_const_mul, ← mean_add _
    (F := fun σ => (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2)
    (G := fun σ => 2 * ((σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2))
    ((hc a).sub (hc b)) (continuous_const.mul ((hc b).sub (hc c))) (continuous_dyadic β a b k s h)]
  exact congrArg _ (funext fun σ => by
    simp only [planar]
    ring)

theorem level_pow_four_le_excess (hca : c ≠ a) (hcb : c ≠ b) :
    level β a b k s h ^ 4 ≤ excess β a b c k s h := by
  rw [excess_eq]
  linarith only [level_pow_four_le hab hβ hs hh k, empty_ge_outer hab hβ hs hh k hca hcb]

theorem excess_le (c : Fin N) : excess β a b c k s h ≤ level β a b k s h ^ 2 +
    2 * mean (dyadicAction β a b k s h) fun σ =>
      (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2 := by
  rw [excess_eq]
  linarith only [planar_le_level_sq hab hβ hs hh k]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
