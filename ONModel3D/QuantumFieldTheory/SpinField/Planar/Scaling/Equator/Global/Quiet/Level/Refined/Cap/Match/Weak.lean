module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convergence against physical quarter tests extends to their
closed range, using the uniform bound for the preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

variable {V : ℕ → H →L[ℂ] H} {Z : ℕ → self B}

theorem point (h : Pairs u v x a 1) (hv : ∀ n, V n ∈ B.commutant)
    (ht : Tendsto (fun n => V n Ω) atTop (𝓝 x)) (X : self B) :
    Tendsto (fun n => ⟪Row.quarter u v X,Gap.start u v (V n)⟫_ℂ)
      atTop (𝓝 ⟪Row.quarter u v X,a⟫_ℂ) := by
  have he : Tendsto (fun n => expect (V n Ω) X.val) atTop (𝓝 (expect x X.val)) := by
    simp only [expect_apply]
    exact ht.inner ((X.val.continuous.tendsto x).comp ht)
  have hx := h _ X.property.1
  rw [Complex.ofReal_one,one_mul] at hx
  refine (hx ▸ he).congr fun n => ?_
  simpa only [Complex.ofReal_one,one_mul] using! Gap.pairing u v (hv n) _ X.property.1

theorem weak (h : Pairs u v x a 1) (hv : ∀ n, V n ∈ B.commutant)
    (ht : Tendsto (fun n => V n Ω) atTop (𝓝 x)) (hb : ∀ n, ‖Gap.start u v (V n)‖ ≤ C)
    (hz : Tendsto (fun j => Row.quarter u v (Z j)) atTop (𝓝 z)) :
    Tendsto (fun n => ⟪z,Gap.start u v (V n)⟫_ℂ) atTop (𝓝 ⟪z,a⟫_ℂ) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hz _ (by positivity :
    0 < ε/2/(C + ‖a‖ + 1))).exists
  rw [dist_comm,dist_eq_norm,lt_div_iff₀ (by positivity)] at hj
  let w := Row.quarter u v (Z j)
  filter_upwards [Metric.tendsto_nhds.mp (point h hv ht (Z j)) _ (half_pos hε)] with n hn
  let y := Gap.start u v (V n)
  have h₁ : dist ⟪z,y⟫_ℂ ⟪w,y⟫_ℂ ≤ ‖z-w‖*C := by
    rw [dist_eq_norm,← inner_sub_left]
    exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  have h₂ : dist ⟪w,a⟫_ℂ ⟪z,a⟫_ℂ ≤ ‖z-w‖*‖a‖ := by
    rw [dist_comm,dist_eq_norm,← inner_sub_left]
    exact norm_inner_le_norm ..
  refine lt_of_le_of_lt (dist_triangle ⟪z,y⟫_ℂ ⟪w,y⟫_ℂ ⟪z,a⟫_ℂ) ?_
  change dist ⟪w,y⟫_ℂ ⟪w,a⟫_ℂ < ε/2 at hn
  change ‖z-w‖*(C+‖a‖+1) < ε/2 at hj
  linarith only [h₁,h₂,hn,hj,norm_nonneg (z-w),dist_triangle ⟪w,y⟫_ℂ ⟪w,a⟫_ℂ ⟪z,a⟫_ℂ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
