module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Hidden
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.LeafBound
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Pendant
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two-point function of the lattice spins along the empty axis is bounded by the one
between a lattice spin and a pendant, so its row sums are at most a constant over the
field, research/critical-state/work/moderate.md, section 1, item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (mean_mono mean_const_mul mean_sub mean_const mean_le)
open Large.Sign (flip average flip_hidden flip_eq unit unit_mul isometry integral_average average_nonneg)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β s h : ℝ} (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (p : Site →+ T)
  (hp : ∀ k, p (Pi.single k 1) ≠ 0)
include hab hβ hs hp

/-- The two-point function of the hidden signs in the action with pendants. -/
theorem average_pendant_nonneg (h : ℝ) (v w : Vertex T) (σ : Vertex T → Spin N) :
    0 ≤ average b (fun σ => (σ v).val b * (σ w).val b * Real.exp (pendantAction β p a b s h σ)) σ := by
  have h1 := average_hidden_nonneg (pendantModel hab hβ hs h p hp) v w σ
  have h2 : (fun σ : Vertex T → Spin N => (σ v).val b * (σ w).val b *
      Real.exp ((pendantModel hab hβ hs h p hp).action σ)) = fun σ =>
        Real.exp (-(s * Fintype.card T)) *
          ((σ v).val b * (σ w).val b * Real.exp (pendantAction β p a b s h σ)) := by
    funext σ
    rw [action_pendantModel, Real.exp_add]
    ring
  rw [h2, Large.Sign.average_mul (fun _ _ => rfl)] at h1
  exact nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)

variable (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
include hs1 hh hh1

theorem lattice_empty_le (x y : T) :
    floor N * mean (pendantAction β p a b s h) (fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b) ≤
      mean (pendantAction β p a b s h) fun σ => (σ (.inl x)).val b * (σ (.inr y)).val b := by
  have hH := continuous_pendant β p a b s h
  have hb := continuous_coordinate b
  let l (u : Spin N) := leaf a b s h (fun t => t.val b) u
  have hl : Continuous l := continuous_leaf s h hb
  let G (σ : Vertex T → Spin N) : ℝ :=
    (σ (.inl x)).val b * (l (σ (.inl y)) - floor N * (σ (.inl y)).val b)
  have hG : Continuous G := (continuous_coord _ b).mul
    ((hl.comp (continuous_apply (Sum.inl y : Vertex T))).sub
      (continuous_const.mul (continuous_coord (Sum.inl y) b)))
  have h1 := mean_leaf β p s h hb (x := y) (a := a) (b := b)
    (G := fun σ => (σ (.inl x)).val b) (continuous_coord _ b)
    fun σ t => by rw [Function.update_of_ne Sum.inl_ne_inr]
  have h2 : 0 ≤ mean (pendantAction β p a b s h) G := by
    refine div_nonneg ?_ (LeeYang.partition_pos hH).le
    rw [← integral_average (a := b) (F := fun σ => G σ * Real.exp (pendantAction β p a b s h σ))
      (hG.mul hH.rexp)]
    refine integral_nonneg fun σ => ?_
    let r := (σ (.inl x)).val b * (σ (.inl y)).val b
    have hf (ε : Vertex T → ℤˣ) : G (flip b ε σ) =
        unit (ε (.inl x)) * unit (ε (.inl y)) * G σ := by
      simp only [G, l, flip_hidden, flip_eq ε σ (.inl y), leaf_reflect hab]
      have h3 : (rotateSpin (isometry b (ε (.inl y))) (σ (.inl y))).val b =
          unit (ε (.inl y)) * (σ (.inl y)).val b := by
        rw [← flip_eq, flip_hidden]
      rw [h3]
      ring
    have hr (ε : Vertex T → ℤˣ) : (flip b ε σ (.inl x)).val b * (flip b ε σ (.inl y)).val b =
        unit (ε (.inl x)) * unit (ε (.inl y)) * r := by
      simp only [flip_hidden, r]
      ring
    have hq : ∃ q : ℝ, 0 ≤ q ∧ G σ = q * r := by
      by_cases h0 : (σ (.inl y)).val b = 0
      · refine ⟨0, le_rfl, ?_⟩
        have h3 := leaf_empty_zero hab s h h0
        simp only [G, l, h0, h3, mul_zero, sub_zero, zero_mul]
      · refine ⟨(l (σ (.inl y)) - floor N * (σ (.inl y)).val b) / (σ (.inl y)).val b, ?_, ?_⟩
        · have h3 := leaf_empty_ge hab hs hs1 hh hh1 (σ (.inl y))
          have h4 : (l (σ (.inl y)) - floor N * (σ (.inl y)).val b) / (σ (.inl y)).val b =
              ((σ (.inl y)).val b * l (σ (.inl y)) - floor N * (σ (.inl y)).val b ^ 2) /
                (σ (.inl y)).val b ^ 2 := by
            field_simp
          rw [h4]
          exact div_nonneg (sub_nonneg.mpr h3) (sq_nonneg _)
        · simp only [G, r]
          field_simp
    obtain ⟨q, hq0, hq⟩ := hq
    have h3 := average_pendant_nonneg hab hβ hs p hp h (.inl x) (.inl y) σ
    have h4 : average b (fun σ => G σ * Real.exp (pendantAction β p a b s h σ)) σ =
        q * average b (fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b *
          Real.exp (pendantAction β p a b s h σ)) σ := by
      simp only [Large.Sign.average, hf, hr, hq]
      refine Eq.trans (congrArg (fun r => (Fintype.card (Vertex T → ℤˣ) : ℝ)⁻¹ * r) ?_)
        (mul_left_comm _ _ _)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ε _ => by ring
    rw [h4]
    exact mul_nonneg hq0 h3
  have h3 : mean (pendantAction β p a b s h) G =
      mean (pendantAction β p a b s h) (fun σ => (σ (.inl x)).val b * l (σ (.inl y))) -
        floor N * mean (pendantAction β p a b s h)
          (fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b) := by
    rw [← mean_const_mul, ← mean_sub _ (F := fun σ => (σ (.inl x)).val b * l (σ (.inl y)))
      (G := fun σ => floor N * ((σ (.inl x)).val b * (σ (.inl y)).val b))
      ((continuous_coord _ b).mul (hl.comp (continuous_apply _)))
      (continuous_const.mul ((continuous_coord _ b).mul (continuous_coord _ b))) hH]
    exact congrArg _ (funext fun σ => by simp only [G]; ring)
  rw [h3] at h2
  rw [h1]
  linarith only [h2]

omit hh in
/-- Item 3: the row sums of the lattice two-point function along the empty axis. -/
theorem lattice_row_le (hh : 0 < h) (x : T) :
    ∑ y, mean (pendantAction β p a b s h) (fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b) ≤
      1 / (floor N * h) := by
  have hf := floor_pos N
  rw [le_div_iff₀ (mul_pos hf hh)]
  have h1 := pendant_ward hab hβ hs hh.le p (.inl x)
  have h2 : (mean (pendantAction β p a b s h) fun σ => (σ (.inl x)).val a) ≤ 1 :=
    mean_le (continuous_pendant β p a b s h) (continuous_coord _ a) fun σ =>
      (abs_le.mp (abs_coordinate_le _ a)).2
  have h3 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
    lattice_empty_le hab hβ hs p hp hs1 hh.le hh1 x y
  rw [← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hh.le
  rw [h1] at h4
  linarith only [h2, h4]

omit hh in
/-- Item 3: the variance of the total of one coordinate of the lattice spins. -/
theorem lattice_total_variance_le (hh : 0 < h) (hc : c ≠ b) :
    covariance (pendantAction β p a b s h) (fun σ => ∑ x, (σ (.inl x)).val c)
        (fun σ => ∑ x, (σ (.inl x)).val c) ≤ Fintype.card T / (floor N * h) := by
  let f : Vertex T → ℝ := Sum.elim (fun _ => 1) fun _ => 0
  have hf (i : Vertex T) : 0 ≤ f i := by cases i; exacts [zero_le_one, le_rfl]
  have hk (k : Fin N) (σ : Vertex T → Spin N) : projection f k σ = ∑ x, (σ (.inl x)).val k := by
    simp [projection, f]
  have hm := continuous_pendant β p a b s h
  have h1 := (le_abs_self _).trans (pendant_covariance_le hab hβ hs hh.le p hc hf hf)
  rw [funext (hk c)] at h1
  refine h1.trans ?_
  simp only [hk, Finset.sum_mul]
  rw [mean_sum hm (F := fun x σ => (σ (.inl x)).val b * ∑ y, (σ (.inl y)).val b) _ fun x _ =>
    (continuous_coord _ b).mul (continuous_finsetSum _ fun y _ => continuous_coord _ b)]
  have h2 (x : T) : mean (pendantAction β p a b s h)
      (fun σ => (σ (.inl x)).val b * ∑ y, (σ (.inl y)).val b) ≤ 1 / (floor N * h) := by
    simp only [Finset.mul_sum]
    rw [mean_sum hm (F := fun y σ => (σ (.inl x)).val b * (σ (.inl y)).val b) _ fun y _ =>
      (continuous_coord _ b).mul (continuous_coord _ b)]
    exact lattice_row_le hab hβ hs p hp hs1 hh1 hh x
  refine (Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
