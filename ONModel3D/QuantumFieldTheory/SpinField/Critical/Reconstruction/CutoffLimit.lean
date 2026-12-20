module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.CutoffDifference

/-! The cutoff limit and its pointwise error. Both are defined by the
same sequence for every complex time tuple and every real spatial tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {h : Reflected M (coordinateFieldMirror 0)} {V : PointFamily h K}
  (A : TimeCutoff V) {k : ℕ} {t q : ℝ}

open Filter
open Vacuum (timeWindow timeQ)
open scoped Topology

private theorem geometric_tail {f : ℕ → ℂ} {j : ℕ} {C : ℝ}
    (hf : ∀ m ≥ j, ‖f (m+1) - f m‖ ≤ C * (1/2:ℝ)^(m+1)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
    dist (limUnder atTop f) (f j) ≤ C * (1/2:ℝ)^j := by
  let g (n : ℕ) := f (n+j)
  let b := C * (1/2:ℝ)^(j+1)
  have hb : (1/2:ℝ) < 1 := by norm_num
  have hg (n : ℕ) : dist (g n) (g (n+1)) ≤ b * (1/2:ℝ)^n := by
    rw [dist_comm,dist_eq_norm]
    unfold g b
    rw [show n+1+j = n+j+1 by omega]
    refine (hf (n+j) (by omega)).trans_eq ?_
    rw [show n+j+1 = j+1+n by omega,pow_add,mul_assoc]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hb hg)
  have hl : Tendsto f atTop (𝓝 (limUnder atTop f)) :=
    tendsto_nhds_limUnder ⟨a,(tendsto_add_atTop_iff_nat j).mp ha⟩
  have hl' : Tendsto g atTop (𝓝 (limUnder atTop f)) := (tendsto_add_atTop_iff_nat j).mpr hl
  have hd := dist_le_of_le_geometric_of_tendsto₀ _ _ hb hg hl'
  rw [show g 0 = f j by simp [g],dist_comm] at hd
  refine ⟨hl,hd.trans_eq ?_⟩
  unfold b
  rw [pow_succ]
  ring

theorem geometric_zero (C : ℝ) :
    Tendsto (fun j : ℕ => C * (1/2:ℝ)^j) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C

def value (t : ℝ) (l : Fin (k+1) → Fin N) (z : OSIITimeGapSpace k)
    (y : Section43SpatialSpace 2 k) : ℂ := limUnder atTop (fun j => dyadic A t l j z y)

theorem window_region (ht : 0 < t) : timeWindow k t ⊆ region k t :=
  fun _ hz j => lt_trans (by linarith : t < 10*t) (hz j)

theorem timeQ_eq (z : OSIITimeGapSpace k) :
    timeQ (coefficient A) z =
      threshold (coefficient A) (k+1) (‖z‖ / osiiTimeBoundaryDistance k z) := by
  simp only [threshold,timeQ,Nat.cast_add,Nat.cast_one]

variable [NeZero k]

theorem convergence (hd : ChartDensity M K) (ht : 0 < t)
    (l : Fin (k+1) → Fin N) {z : OSIITimeGapSpace k} (hz : z ∈ timeWindow k t)
    (y : Section43SpatialSpace 2 k) {j : ℕ}
    (hq : timeQ (coefficient A) z ≤ scale (coefficient A) (k+1) j) :
    Tendsto (fun n => dyadic A t l n z y) atTop (𝓝 (value A t l z y)) ∧
    dist (value A t l z y) (dyadic A t l j z y) ≤ (sqrt (A.B t))^(k+1) * (1/2:ℝ)^j :=
  geometric_tail (f := fun n => dyadic A t l n z y) (fun _ hm =>
    dyadic_sub A hd ht l hz y (hq.trans (scale_mono (coefficient_one A) _ hm)))

theorem value_bound (hd : ChartDensity M K) (ht : 0 < t)
    (l : Fin (k+1) → Fin N) {z : OSIITimeGapSpace k} (hz : z ∈ timeWindow k t)
    (y : Section43SpatialSpace 2 k) :
    ‖value A t l z y‖ ≤ (sqrt (A.C * (1+t⁻¹^3)))^(k+1) *
      ((sqrt (2 * timeQ (coefficient A) z))^(k+1) + 1) := by
  have hδ := Vacuum.gap_pos (Vacuum.timeWindow_subset ht hz)
  obtain ⟨j,hj,hj'⟩ := scale_covers (coefficient_one A) (k+1)
    (show 0 ≤ ‖z‖ / osiiTimeBoundaryDistance k z by positivity)
  rw [← timeQ_eq A z] at hj hj'
  have he := (convergence A hd ht l hz y hj).2
  have hb := cutoff_bound A ht l (scale (coefficient A) (k+1) j) (window_region ht hz) y
  have hr := pow_le_pow_left₀ (radius_nonneg A _ _) (radius_mono A t hj') (k+1)
  have hp : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [← A.B_eq]
  have htriangle := dist_triangle (value A t l z y) (dyadic A t l j z y) 0
  rw [dist_zero_right,dist_zero_right,add_comm] at htriangle
  refine htriangle.trans
    ((add_le_add (hb.trans hr) (he.trans (mul_le_of_le_one_right (by positivity) hp))).trans_eq ?_)
  rw [radius,mul_pow,mul_add,mul_one]

theorem value_real (hd : ChartDensity M K) (ht : 0 < t)
    (l : Fin (k+1) → Fin N) {τ : Fin k → ℝ} (hτ : ∀ j, 10*t < τ j)
    (y : Section43SpatialSpace 2 k) :
    value A t l (fun j => τ j) y = realValue K l τ y := by
  let z (j : Fin k) := (τ j : ℂ)
  have hz : z ∈ timeWindow k t := hτ
  have hτ' : ∀ j, t < τ j := window_region ht hz
  obtain ⟨j,hj⟩ := (scale_eventually (coefficient_one A) (k+1) (timeQ (coefficient A) z)).exists
  apply tendsto_nhds_unique (convergence A hd ht l hz y hj).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := (tendsto_add_atTop_iff_nat 1).mpr (geometric_zero ((sqrt (A.B t))^(k+1)))
  filter_upwards [scale_eventually (coefficient_one A) (k+1) (threshold (coefficient A) (k+1) 1),
    hm.eventually (gt_mem_nhds hε)] with n hn hn'
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (dyadic_real A hd ht l hτ' y hn) hn'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
