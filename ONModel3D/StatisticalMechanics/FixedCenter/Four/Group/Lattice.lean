module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Group.Block
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Group.Sphere
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Parameter
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Physical
import Mathlib.Tactic

/-! The transverse two-point comparison on the lattice supplies the
low-frequency cost of the harmonic in the pendant model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group

open MeasureTheory LeeYang PhaseDiagram Moderate
open Five.Harmonic (second continuous_second)
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N} {β s h u α : ℝ} {k : ℕ}
open Record (lattice Regular readings continuous_site continuous_dyadicAction integral_lattice
  integrable_continuous)
open Filter

local notation "T" => DyadicTorus k

/-- The pointwise input for the lower frequencies in center/sensitive.md. -/
def Comparison (β : ℝ) (a b : Fin N) (A : ℝ) : Prop :=
  ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 → ∀ i j : DyadicTorus k,
    let H := dyadicAction β a b k s h
    let M := mean H fun σ => (σ (.inl 0)).val a
    let K := mean H fun σ => (σ (.inl i)).val b * (σ (.inl j)).val b
    covariance H (fun σ => second a b (σ (.inl i))) (fun σ => second a b (σ (.inl j))) ≤
      A * (M^2 * K + K^2)

theorem same_site {F : Spin N → ℝ} (hf : Continuous F) (x y : T) :
    (∫ ω, F (ω x) ∂lattice β a b k s h) = ∫ ω, F (ω y) ∂lattice β a b k s h := by
  rw [integral_lattice (continuous_site hf x), integral_lattice (continuous_site hf y)]
  exact (Compare.mean_lattice_site β (dyadicProjection k) s h a b x F).trans
    (Compare.mean_lattice_site β (dyadicProjection k) s h a b y F).symm

theorem centered_eq {F : Spin N → ℝ} (hf : Continuous F) (z x y : T) :
    centered (lattice β a b k s h) F (∫ ω, F (ω z) ∂lattice β a b k s h) x y =
      covariance (dyadicAction β a b k s h) (fun σ => F (σ (.inl x)))
        (fun σ => F (σ (.inl y))) := by
  let μ := lattice β a b k s h
  let m := ∫ ω, F (ω z) ∂μ
  have hx := continuous_site hf x
  have hy := continuous_site hf y
  have h1 : (∫ ω, F (ω x) ∂μ) = m := same_site hf x z
  have h2 : (∫ ω, F (ω y) ∂μ) = m := same_site hf y z
  have hi (i j : T) : Integrable (fun ω => F (ω i) * F (ω j)) μ :=
    integrable_continuous ((continuous_site hf i).mul (continuous_site hf j))
  have h3 : (∫ ω, F (ω x) * F (ω y) ∂μ) =
      mean (dyadicAction β a b k s h) (fun σ => F (σ (.inl x)) * F (σ (.inl y))) :=
    integral_lattice (hx.mul hy)
  have h4 (i : T) : (∫ ω, F (ω i) ∂μ) =
      mean (dyadicAction β a b k s h) (fun σ => F (σ (.inl i))) :=
    integral_lattice (continuous_site hf i)
  rw [covariance, ← h3, ← h4, ← h4]
  change (∫ ω, (F (ω x) - m) * (F (ω y) - m) ∂μ) = _
  simp only [sub_mul, mul_sub]
  have hl := (integrable_continuous (μ := μ) hy).const_mul m
  have hr := (integrable_continuous (μ := μ) hx).mul_const m
  have ht := integrable_const (μ := μ) (m * m)
  erw [integral_sub ((hi x y).sub hl) (hr.sub ht), integral_sub (hi x y) hl, integral_sub hr ht,
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul, h1, h2]
  ring

def attachScale (N : ℕ+) := (2 + 4 * Real.exp 4) / Compare.response N

theorem lower_magnetization (hab : a ≠ b) (hβ : 0 < β)
    (w : Pressure.Window β a b k u s h) (hu : u ≤ 1/8) (ha : α ≤ 2)
    (hm : level β a b k s h ≤ 2 * u ^ α) :
    (mean (dyadicAction β a b k s h) fun σ => (σ (.inl 0)).val a)^2 ≤
      attachScale N ^ 2 * (u ^ α) ^ 2 := by
  let m := mean (dyadicAction β a b k s h) fun σ => (σ (.inl 0)).val a
  have hm0 : 0 ≤ m :=
    Compare.pendant_first_nonneg hab hβ.le w.plane w.hpos.le (dyadicProjection k) _
  have hw : |level β a b k s h - Compare.response N * m| ≤ 2 * Real.exp 4 * (h + s) :=
    Compare.mean_attach hab w.plane w.sle w.hpos.le w.upper (dyadicProjection k) 0 a
  have hx := Real.rpow_le_rpow_of_exponent_ge w.pos w.small
    (show α ≤ 16 by linarith only [ha])
  rw [← mul_pow]
  apply pow_le_pow_left₀ hm0 _ 2
  rw [attachScale, div_mul_eq_mul_div, le_div_iff₀ (Compare.response_pos N)]
  linarith only [hm, (abs_le.mp hw).1, mul_le_mul_of_nonneg_left
    (add_le_add ((w.hle hu).trans hx) (w.width_le.trans hx)) (Real.exp_pos 4).le]

def lowCost (N : ℕ+) (A C : ℝ) : ℝ :=
  A * (attachScale N ^ 2 * (1936 * C + 2) + squareCost C)

theorem lowCost_nonneg {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) : 0 ≤ lowCost N A C := by
  have := squareCost_nonneg hC
  unfold lowCost
  positivity

theorem low_second (hab : a ≠ b) (hβ : 0 < β) {A C : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hc : Comparison β a b A)
    (w : Pressure.Window β a b k u s h) (hu : u ≤ 1/8) (ha : α ≤ 2)
    (hm : level β a b k s h ≤ 2 * u ^ α)
    (hreg : Regular (lattice β a b k s h) (readings hab) C (Record.ripple N k h))
    {i : ℕ} (hi : i ≤ k+2) (hr : Record.ripple N k h ≤ 1 / (2:ℝ)^i) (x : T) :
    let μ := lattice β a b k s h
    let F := second a b
    (∫ ω, (smooth F i x ω - ∫ η, F (η x) ∂μ)^2 ∂μ) ≤
      lowCost N A C * ((u ^ α)^2 / (2:ℝ)^i + 1 / ((2:ℝ)^i)^2) := by
  intro μ F
  let W (t : Spin N) := t.val b
  let H := dyadicAction β a b k s h
  let M := mean H fun σ => (σ (.inl 0)).val a
  have hw : W ∈ readings hab := Record.coordinate_mem hab b
  have h0 (x : T) : (∫ ω, W (ω x) ∂μ) = 0 :=
    (integral_lattice (continuous_site (Compare.continuous_coordinate b) x)).trans
      (Compare.mean_pendant_zero (dyadicProjection k) b hab.symm (.inl x))
  have hK (y z : T) : gram μ W 0 y z =
      mean H (fun σ => (σ (.inl y)).val b * (σ (.inl z)).val b) := by
    simp only [gram, smooth_zero]
    have hv := Compare.continuous_coordinate b
    exact integral_lattice ((continuous_site hv y).mul (continuous_site hv z))
  have hF : Continuous F := continuous_second a b
  have hcmp (y z : T) : centered μ F (∫ ω, F (ω x) ∂μ) y z ≤
      A * (M^2 * gram μ W 0 y z + gram μ W 0 y z ^ 2) := by
    rw [centered_eq hF, hK]
    exact hc k s h w.plane w.sle w.hpos w.upper y z
  refine (block_centered_le hreg hC hw h0 hi hr hF hA.le hcmp x).trans ?_
  have hs := squareCost_nonneg hC.le
  have ht := lower_magnetization hab hβ w hu ha hm
  rw [lowCost, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [add_mul]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [show attachScale N ^ 2 * (u ^ α) ^ 2 * ((1936 * C + 2) / (2 : ℝ)^i) =
        attachScale N ^ 2 * (1936 * C + 2) * ((u ^ α)^2 / (2:ℝ)^i) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group
end
