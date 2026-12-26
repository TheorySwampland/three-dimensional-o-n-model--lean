module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Regular
import Mathlib.Tactic

/-! A dual form of edge domination. Against any continuous reading the
squared correlations of all block differences cost at most the square of
the block side times the second moment of the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group

open MeasureTheory LeeYang PhaseDiagram Moderate
open Record (Regular continuous_site continuous_block integrable_continuous)
open Domination (block)

variable {N : ℕ+} {k : ℕ} {S : Set (Spin N → ℝ)} {F : Spin N → ℝ} {C r : ℝ}
  {μ : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure μ]
local notation "T" => DyadicTorus k
local notation "Ω" => (DyadicTorus k → Spin N)

/-- Averages of the same observable over dyadic cubes at each site. -/
def smooth (F : Spin N → ℝ) (j : ℕ) (x : T) (ω : Ω) : ℝ :=
  block (2 ^ j) (fun y => F (ω y)) x

theorem continuous_smooth (hf : Continuous F) (j : ℕ) (x : T) :
    Continuous (smooth F j x) :=
  continuous_block hf _ _

theorem smooth_zero (F : Spin N → ℝ) (x : T) (ω : Ω) : smooth F 0 x ω = F (ω x) := by
  rw [smooth, pow_zero, Record.block_one]

theorem difference_square (h : Regular μ S C r) (hC : 0 < C) (hF : F ∈ S)
    (j : ℕ) {v : Ω → ℝ} (hv : Continuous v) :
    (∑ x, (∫ ω, (F (ω x) - smooth F j x ω) * v ω ∂μ) ^ 2) ≤
      72 * C * ((2 : ℝ) ^ j) ^ 2 * ∫ ω, v ω ^ 2 ∂μ := by
  let d (x : T) (ω : Ω) := F (ω x) - smooth F j x ω
  let q (x : T) := ∫ ω, d x ω * v ω ∂μ
  let f (ω : Ω) := ∑ x, q x * d x ω
  have hd (x : T) : Continuous (d x) :=
    (continuous_site (h.continuous F hF) x).sub (continuous_smooth (h.continuous F hF) j x)
  have hc : Continuous f := continuous_finsetSum _ fun x _ => (hd x).const_mul _
  have hi : 0 ≤ ∫ ω, v ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  change (∑ x, q x ^ 2) ≤ _
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (q i))).eq_or_lt with hq | hq
  · rw [← hq]
    positivity
  have hz (z : ℝ) : (∫ ω, Real.exp (z * f ω) ∂μ) ≤
      Real.exp (C * (9 * ((2 : ℝ) ^ j) ^ 2) * (∑ x, q x ^ 2) * z ^ 2) := by
    have hz := h.high hC hF (R := 2 ^ j) (by positivity) (fun x => z * q x)
    simp only [mul_pow z, ← Finset.mul_sum] at hz
    have he (ω : Ω) : z * f ω = ∑ x, (z * q x) * d x ω := by
      simp only [f, Finset.mul_sum, mul_assoc]
    simp only [he]
    refine hz.trans_eq (congrArg Real.exp ?_)
    push_cast
    ring
  have hb := Record.second_moment_le hc (by positivity) hz
  have hp := Large.Cylinder.sq_integral_mul_le (ρ := μ) hc hv
  have he : (∫ ω, f ω * v ω ∂μ) = ∑ x, q x ^ 2 := by
    simp only [f, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum (f := fun x ω => q x * (d x ω * v ω)) _ fun x _ =>
      integrable_continuous (((hd x).mul hv).const_mul (q x))]
    exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, sq]
  rw [he, sq] at hp
  apply le_of_mul_le_mul_left _ hq
  exact hp.trans ((mul_le_mul_of_nonneg_right hb hi).trans_eq (by ring))

theorem layer_square (h : Regular μ S C r) (hC : 0 < C) (hF : F ∈ S)
    (s : Finset T) (j : ℕ) {v : Ω → ℝ} (hv : Continuous v) :
    (∑ x ∈ s, (∫ ω, (smooth F j x ω - smooth F (j+1) x ω) * v ω ∂μ) ^ 2) ≤
      720 * C * ((2 : ℝ) ^ j) ^ 2 * ∫ ω, v ω ^ 2 ∂μ := by
  let d (n : ℕ) (x : T) (ω : Ω) := (F (ω x) - smooth F n x ω) * v ω
  have hd (n : ℕ) (x : T) : Integrable (d n x) μ := by
    have hc := h.continuous F hF
    exact integrable_continuous (((continuous_site hc x).sub (continuous_smooth hc n x)).mul hv)
  have ha (x : T) : (∫ ω, (smooth F j x ω - smooth F (j+1) x ω) * v ω ∂μ) ^ 2 ≤
      2 * (∫ ω, d (j+1) x ω ∂μ) ^ 2 + 2 * (∫ ω, d j x ω ∂μ) ^ 2 := by
    have he (ω : Ω) : (smooth F j x ω - smooth F (j+1) x ω) * v ω =
        d (j+1) x ω - d j x ω := by unfold d; ring
    simp only [he]
    rw [integral_sub (hd _ _) (hd _ _)]
    nlinarith only [sq_nonneg ((∫ ω, d (j+1) x ω ∂μ) + ∫ ω, d j x ω ∂μ)]
  refine (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans
    ((Finset.sum_le_sum (fun x _ => ha x)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (difference_square h hC hF (j+1) hv) zero_le_two)
    (mul_le_mul_of_nonneg_left (difference_square h hC hF j hv) zero_le_two)).trans_eq ?_
  rw [pow_succ]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group
end
