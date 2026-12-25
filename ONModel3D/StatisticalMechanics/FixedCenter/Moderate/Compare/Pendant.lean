module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Shift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The comparison inequalities for the torus with pendants: covariances, the Ward
identity, the variance of the total field coordinate, and the readings of one pendant,
research/critical-state/work/moderate.md, section 1, items 1, 2 and 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (mean_mono mean_const_mul mean_sub mean_add)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {a b c : Fin N}
  {β s h : ℝ} (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hh : 0 ≤ h) (p : Site →+ T)

include hab hβ hs hh

theorem pendant_covariance_direction_le {f g : Vertex T → ℝ} {d e : Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hd : ∑ j ∈ Finset.univ.erase b, d j ^ 2 ≤ 1) (he : ∑ j ∈ Finset.univ.erase b, e j ^ 2 ≤ 1) :
    |covariance (pendantAction β p a b s h)
        (fun σ => ∑ j ∈ Finset.univ.erase b, d j * projection f j σ)
        (fun σ => ∑ j ∈ Finset.univ.erase b, e j * projection g j σ)| ≤
      mean (pendantAction β p a b s h) fun σ => projection f b σ * projection g b σ := by
  rw [pendantAction_eq]
  exact (easy_pendant hab hβ hs hh).covariance_direction_le _ _ hf hg hd he

theorem pendant_covariance_le {f g : Vertex T → ℝ} (hc : c ≠ b)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    |covariance (pendantAction β p a b s h) (projection f c) (projection g c)| ≤
      mean (pendantAction β p a b s h) fun σ => projection f b σ * projection g b σ := by
  rw [pendantAction_eq]
  exact (easy_pendant hab hβ hs hh).covariance_coord_le _ _ hc hf hg

theorem pendant_empty_nonneg (v w : Vertex T) :
    0 ≤ mean (pendantAction β p a b s h) fun σ => (σ v).val b * (σ w).val b := by
  rw [pendantAction_eq]
  exact empty_nonneg (easy_pendant hab hβ hs hh) _ _ v w

theorem pendant_first_nonneg (v : Vertex T) :
    0 ≤ mean (pendantAction β p a b s h) fun σ => (σ v).val a := by
  rw [pendantAction_eq]
  exact first_nonneg (easy_pendant hab hβ hs hh) _ _ v

/-- The Ward identity: the row sum over the pendants is the magnetization. -/
theorem pendant_ward (v : Vertex T) :
    h * ∑ y, mean (pendantAction β p a b s h) (fun σ => (σ v).val b * (σ (.inr y)).val b) =
      mean (pendantAction β p a b s h) fun σ => (σ v).val a := by
  have := ward (easy_pendant (T := T) hab hβ hs hh) source (sink p) v
  rw [← pendantAction_eq] at this
  rw [← this, Fintype.sum_sum_type]
  simp only [load, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.mul_sum]

theorem pendant_split_nonneg (v w : Vertex T) : 0 ≤ mean (pendantAction β p a b s h) fun σ =>
    (σ v).val a * (σ w).val a - (σ v).val b * (σ w).val b := by
  rw [pendantAction_eq]
  exact split_mean_nonneg (easy_pendant hab hβ hs hh) _ _ v w

theorem pendant_pow_four_le (v : Vertex T) :
    (mean (pendantAction β p a b s h) fun σ => (σ v).val a) ^ 4 ≤
      mean (pendantAction β p a b s h) fun σ => (σ v).val a ^ 2 - (σ v).val b ^ 2 := by
  rw [pendantAction_eq]
  exact first_pow_four_le (easy_pendant hab hβ hs hh) _ _ v

omit [AddCommGroup T] hab hβ hs hh in
theorem projection_single [DecidableEq T] (v : Vertex T) (k : Fin N) (σ : Vertex T → Spin N) :
    projection (Pi.single v (1:ℝ)) k σ = (σ v).val k := by
  simp [projection, Pi.single_apply]

/-- The variance of one coordinate is at most the second moment along the empty axis. -/
theorem pendant_variance_le (hc : c ≠ b) (v : Vertex T) :
    mean (pendantAction β p a b s h) (fun σ => (σ v).val c ^ 2) -
        (mean (pendantAction β p a b s h) fun σ => (σ v).val c) ^ 2 ≤
      mean (pendantAction β p a b s h) fun σ => (σ v).val b ^ 2 := by
  classical
  have h0 (i : Vertex T) : 0 ≤ (Pi.single v (1:ℝ) : Vertex T → ℝ) i := by
    rw [Pi.single_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  have := (le_abs_self _).trans (pendant_covariance_le hab hβ hs hh p hc h0 h0)
  simpa only [covariance, funext (projection_single v c), projection_single, ← sq] using this

/-- The anisotropy in the plane is at most the square of the magnetization. -/
theorem pendant_split_le (v : Vertex T) :
    mean (pendantAction β p a b s h) (fun σ => (σ v).val a ^ 2 - (σ v).val b ^ 2) ≤
      (mean (pendantAction β p a b s h) fun σ => (σ v).val a) ^ 2 := by
  have hc := continuous_pendant β p a b s h
  rw [mean_sub _ (F := fun σ => (σ v).val a ^ 2) (G := fun σ => (σ v).val b ^ 2)
    ((continuous_coord v a).pow 2) ((continuous_coord v b).pow 2) hc]
  linarith only [pendant_variance_le hab hβ hs hh p hab v]

/-- An outer coordinate has the smaller second moment. -/
theorem pendant_outer_le (hca : c ≠ a) (hcb : c ≠ b) (v : Vertex T) :
    mean (pendantAction β p a b s h) (fun σ => (σ v).val c ^ 2) ≤
      mean (pendantAction β p a b s h) fun σ => (σ v).val b ^ 2 := by
  have := pendant_variance_le hab hβ hs hh p hcb v
  rwa [mean_pendant_zero p b hca, sq (0:ℝ), zero_mul, sub_zero] at this

omit hh in
/-- Item 2: the variance of the total field coordinate of the pendants. -/
theorem pendant_total_variance_le (hh : 0 < h) (hc : c ≠ b) :
    covariance (pendantAction β p a b s h) (fun σ => ∑ x, (σ (.inr x)).val c)
        (fun σ => ∑ x, (σ (.inr x)).val c) ≤
      Fintype.card T * (mean (pendantAction β p a b s h) fun σ => (σ (.inr 0)).val a) / h := by
  have hl (i : Vertex T) : 0 ≤ load 1 i := by cases i; exacts [le_rfl, zero_le_one]
  have hp (k : Fin N) (σ : Vertex T → Spin N) :
      projection (load 1) k σ = ∑ x, (σ (.inr x)).val k := by
    simp [projection, load]
  have hm := continuous_pendant β p a b s h
  have h1 := (le_abs_self _).trans (pendant_covariance_le hab hβ hs hh.le p hc hl hl)
  rw [funext (hp c)] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [hp, Finset.sum_mul]
  rw [mean_sum hm (F := fun x σ => (σ (.inr x)).val b * ∑ y, (σ (.inr y)).val b) _ fun x _ =>
    (continuous_coord _ b).mul (continuous_finsetSum _ fun y _ => continuous_coord _ b)]
  have h2 (x : T) : mean (pendantAction β p a b s h)
      (fun σ => (σ (.inr x)).val b * ∑ y, (σ (.inr y)).val b) =
        (mean (pendantAction β p a b s h) fun σ => (σ (.inr 0)).val a) / h := by
    simp only [Finset.mul_sum]
    rw [mean_sum hm (F := fun y σ => (σ (.inr x)).val b * (σ (.inr y)).val b) _ fun y _ =>
      (continuous_coord _ b).mul (continuous_coord _ b), eq_div_iff hh.ne', mul_comm,
      pendant_ward hab hβ hs hh.le p, mean_pendant_site β p s h a b x fun s => s.val a]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
