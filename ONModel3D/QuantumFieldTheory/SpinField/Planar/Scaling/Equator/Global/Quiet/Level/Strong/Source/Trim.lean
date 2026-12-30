module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A radial cutoff leaves the entire equatorial neighborhood
unchanged on each compact set. Its normalized source converges in
the physical Hilbert norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future space)
open NonGaussian (betaChi)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {Δ c A : ℝ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}

def trim (n : ℕ) (x : Point 2) : ℝ :=
  smoothTransition ((n : ℝ) + 1 - radius x ^ 2)

def trimmed (n : ℕ) (F : Point 2 → ℝ) (x : Point 2) := F x * trim n x

theorem trim_smooth (n : ℕ) : ContDiff ℝ ∞ (trim n) :=
  smoothTransition.contDiff.comp (contDiff_const.sub Sphere.smooth_radius)

theorem trim_nonneg (n : ℕ) (x : Point 2) : 0 ≤ trim n x := smoothTransition.nonneg _

theorem trim_le (n : ℕ) (x : Point 2) : trim n x ≤ 1 := smoothTransition.le_one _

theorem trimmed_eq {n : ℕ} {x : Point 2} (h : radius x ^ 2 ≤ n) :
    trimmed n F x = F x := by
  rw [trimmed,trim,smoothTransition.one_of_one_le (by linarith only [h]),mul_one]

theorem trimmed_eq_on (F : Point 2 → ℝ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ‖x‖ ≤ R → trimmed n F x = F x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*R)^2)] with n hn x hx
  have hp : 0 ≤ radius x := Real.sqrt_nonneg _
  exact trimmed_eq ((pow_le_pow_left₀ hp ((Collision.Ring.radius_le_two_norm x).trans
    (mul_le_mul_of_nonneg_left hx zero_le_two)) 2).trans hn)

theorem trimmed_compact (F : Point 2 → ℝ) (n : ℕ) : HasCompactSupport (trimmed n F) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (n+1 : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hx ?_)
  rw [trimmed,trim,smoothTransition.zero_of_nonpos
    (by linarith only [h,sq_nonneg (radius x - 1)]),mul_zero]

theorem trimmed_upper {d : ℝ} (h : Upper d A F) (n : ℕ) : Upper d A (trimmed n F) :=
  h.mul (trim_smooth n).contDiffOn (trim_nonneg n) (trim_le n)

theorem trimmed_limit (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Upper (3-Δ) A F)
    (hX : DensityReads hu (future.indicator F) X)
    {Y : ℕ → Lp ℝ 2 Q.toMeasure}
    (hY : ∀ n, DensityReads hu (future.indicator (trimmed n F)) (Y n)) :
    Tendsto Y atTop (𝓝 X) := by
  let D (n : ℕ) := fun x => F x * (1 - trim n x)
  have hd (n : ℕ) : Upper (3-Δ) A (D n) :=
    h.mul (φ := fun x => 1 - trim n x) (contDiffOn_const.sub (trim_smooth n).contDiffOn)
      (fun x => sub_nonneg.mpr (trim_le n x)) fun x => sub_le_self _ (trim_nonneg n x)
  have he (n : ℕ) : DensityReads hu (future.indicator (D n)) (X - Y n) :=
    hX.split hΔ h (trim_smooth n).contDiffOn (trim_nonneg n) (trim_le n) (hY n)
  have hm (n : ℕ) (x) : |future.indicator (D n) x| ≤ A * Sphere.weight (3-Δ) x := by
    rw [abs_of_nonneg ((hd n).indicate.nonneg x)]
    exact (hd n).indicate.le x
  have hl : ∀ x, Tendsto (fun n => future.indicator (D n) x) atTop (𝓝 (0 : ℝ)) := by
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x ^ 2)] with n hn
    have ht : trim n x = 1 := smoothTransition.one_of_one_le (by linarith only [hn])
    by_cases hx : x ∈ future
    · simp only [indicator_of_mem hx,D,ht,sub_self,mul_zero]
    rw [indicator_of_notMem hx]
  have ht := energy_tendsto hΔ (F := fun _ => 0) (fun n => (hd n).measurable) hm hl
  have hz : energy Δ (fun _ : Point 2 => (0:ℝ)) = 0 := by simp [energy]
  rw [hz] at ht
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (hs.congr fun n => ?_)
  rw [← (he n).norm_sq hΔ,Real.sqrt_sq (norm_nonneg _),norm_sub_rev]

theorem fieldSource_limit {σ : ℝ} (hσ : 0 < σ)
    {Y : ℕ → Lp ℝ 2 Q.toMeasure} (ht : Tendsto Y atTop (𝓝 X))
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : ∀ n, MemLp (fun w => exp (Y n w)) 2 Q.toMeasure)
    (hn : 0 < ‖expVector hx‖)
    (hX : Tame Q.toMeasure rate σ X) (hY : ∀ n, Tame Q.toMeasure rate σ (Y n)) :
    Tendsto (fun n => fieldSource (hy n)) atTop (𝓝 (fieldSource hx)) := by
  have hv : Tendsto (fun n => expVector (hy n)) atTop (𝓝 (expVector hx)) := by
    let D (n : ℕ) := ‖Y n - X‖ + 1/((n:ℝ)+1)
    have hd : Tendsto D atTop (𝓝 0) := by
      simpa only [zero_add] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hl := ((hd.const_mul (4:ℝ)).mul_const (exp (4 * (σ^2/(2*rate))))).sqrt
    rw [mul_zero,zero_mul,sqrt_zero] at hl
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hl)
    intro n
    have he := expVector_compare (hy n) hx hσ (hY n) hX
      (show 0 < D n by unfold D; positivity) (le_add_of_nonneg_right (by positivity))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt he)
  exact ((Complex.continuous_ofReal.tendsto _).comp (hv.norm.inv₀ hn.ne')).smul hv

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem compact_sources (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (h : Upper (3-Δ) A F) (hA : 0 < A)
    (hX : DensityReads hu (future.indicator F) X)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    ∃ v : ℕ → space Q, Tendsto v atTop (𝓝 (fieldSource hx)) ∧ (∀ n, ‖v n‖ = 1) ∧
      ∀ n, ∃ (Y : Lp ℝ 2 Q.toMeasure) (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure),
        DensityReads hu (future.indicator (trimmed n F)) Y ∧ fieldSource hy = v n := by
  have hd : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  choose Y hY using fun n => (trimmed_upper h n).reads hu hd
  have hy (n) := (hY n).exp_mem hΔ hr (trimmed_upper h n) hA
  have hp := hX.one_le hν hS ha hl hn hΔ hr h hx
  have hp' (n) := (hY n).one_le hν hS ha hl hn hΔ hr (trimmed_upper h n) (hy n)
  refine ⟨fun n => fieldSource (hy n),?_,fun n =>
    fieldSource_norm _ (zero_lt_one.trans_le (hp' n)),fun n => ⟨Y n,hy n,hY n,rfl⟩⟩
  exact fieldSource_limit (mul_pos hA (prepareScale_pos Δ)) (trimmed_limit hd h hX hY) hx hy
    (zero_lt_one.trans_le hp) (hX.control hΔ hr h hA)
    (fun n => (hY n).control hΔ hr (trimmed_upper h n) hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
