module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Euclidean
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! An explicit nonzero Euclidean reading in susceptibility units. This
does not require an infrared estimate, and makes no assertion about
noncoincident points or about arbitrary signed probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

def plateauBump : ContDiffBump (0 : Point 2) :=
  ⟨2, 3, by norm_num, by norm_num⟩

/-- A smooth compactly supported probe equal to one on the cube of radius two. -/
def plateau : RealTest := plateauBump.hasCompactSupport.toSchwartzMap plateauBump.contDiff

theorem plateau_nonneg (x : Point 2) : 0 ≤ plateau x := plateauBump.nonneg' x

theorem plateau_one {x : Point 2} (hx : ‖x‖ ≤ 2) : plateau x = 1 := by
  apply plateauBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx

theorem plateau_ne_zero : plateau ≠ 0 := by
  intro he
  have h := plateau_one (x := 0) (by simp)
  rw [he] at h
  exact zero_ne_one h

theorem plateau_sample {a : Spacing} (ha : a.val ≤ 1) {x : Site}
    (hx : x ∈ box (2 * meshRadius a)) : plateau (latticePoint a.val x) = 1 := by
  apply plateau_one
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
  intro i
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have he : |(x i : ℝ)| ≤ 2 * (meshRadius a : ℝ) := by
    rw [abs_le]
    exact_mod_cast hi
  change ‖a.val * (x i : ℝ)‖ ≤ 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos a.property]
  refine (mul_le_mul_of_nonneg_left he a.property.le).trans ?_
  linarith [meshRadius_mul_le_one ha]

theorem add_mem_double_box {n : ℕ} {x y : Site} (hx : x ∈ box n) (hy : y ∈ box n) :
    x + y ∈ box (2 * n) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
  rw [Pi.add_apply, Finset.mem_Icc]
  omega

theorem cube_le_card_box (n : ℕ) : n^3 ≤ (box n).card := by
  rw [box, Fintype.card_piFinset, Fin.prod_const, Int.card_Icc]
  exact Nat.pow_le_pow_left (by omega) _

/-- Count all pairs (x,x+d) with x and d in the radius-n cube.
The susceptibility cancels without any comparison between scales. -/
theorem one_le_spinForm_of_plateau (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    {n : ℕ} (hn : 0 < n) {S : Finset Site} (hS : box (2*n) ⊆ S)
    {c : Site → ℝ} (hc : ∀ x, 0 ≤ c x) (he : ∀ x ∈ box (2*n), c x = amplitude ν n) :
    1 ≤ spinForm ν S c := by
  have h0 : (0 : Site) ∈ box n := by simp [box, Fintype.mem_piFinset]
  have hsub : box n ⊆ box (2*n) := fun x hx => by
    simpa only [add_zero] using add_mem_double_box hx h0
  have ht (x y : Site) : 0 ≤ c x * c y * spinTwoPoint ν (y-x) :=
    mul_nonneg (mul_nonneg (hc x) (hc y)) (hg _)
  calc
    1 = (n : ℝ)^3 * ((amplitude ν n)^2 * susceptibility ν n) := by
      rw [← amplitude_sq_mul hg hn]
      ring
    _ ≤ ((box n).card : ℝ) * ((amplitude ν n)^2 * susceptibility ν n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cube_le_card_box n)
        (mul_nonneg (sq_nonneg _) (susceptibility_pos hg n).le)
    _ = ∑ _x ∈ box n, (amplitude ν n)^2 * susceptibility ν n := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ box n, ∑ y ∈ S, c x * c y * spinTwoPoint ν (y-x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [susceptibility, Finset.mul_sum]
      refine Finset.sum_le_sum_of_injOn (fun d => x + d)
        (fun _ _ _ _ he => add_left_cancel he) ?_ ?_ (fun y _ _ => ht x y)
      · intro y hy
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
        exact hS (add_mem_double_box hx hd)
      · intro d hd
        rw [he _ (hsub hx), he _ (add_mem_double_box hx hd), add_sub_cancel_left, sq]
    _ ≤ spinForm ν S c := Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans hS)
      (fun x _ _ => Finset.sum_nonneg fun y _ => ht x y)

theorem IsCriticalSpinState.plateau_lower (hν : IsCriticalSpinState ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) {a : Spacing} (ha : a.val ≤ 1) (i : Fin N) :
    1 / (N : ℝ) ≤ ∫ σ, (F a σ (componentTest i plateau))^2 ∂ν.toMeasure := by
  apply ge_of_tendsto (tendsto_integral_cutoff hF a i plateau (continuous_id.pow 2))
  filter_upwards [eventually_ge_atTop (box (2 * meshRadius a))] with S hS
  change 1 / (N : ℝ) ≤ ∫ σ, (cutoff ν a i plateau S σ)^2 ∂ν.toMeasure
  rw [hν.integral_cutoff_sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply one_le_spinForm_of_plateau hg (meshRadius_pos a) hS
  · exact fun x => mul_nonneg (amplitude_pos hg (meshRadius_pos a)).le (plateau_nonneg _)
  · intro x hx
    rw [sampleCoeff, plateau_sample ha hx, mul_one]

theorem IsCriticalSpinState.plateau_limit_lower (hν : IsCriticalSpinState ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) {a : ℕ → Spacing} (ha : Vanishing a)
    {μ : FieldLaw N} (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) (i : Fin N) :
    1 / (N : ℝ) ≤ ∫ ω, (ω (componentTest i plateau))^2 ∂μ.toMeasure := by
  apply ge_of_tendsto (hF.power_tendsto hl _ 2)
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with j hj
  exact hν.plateau_lower hF hj i

theorem IsCriticalSpinState.limit_ne_dirac (hν : IsCriticalSpinState ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) {a : ℕ → Spacing} (ha : Vanishing a)
    {μ : FieldLaw N} (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    μ.toMeasure ≠ Measure.dirac 0 := by
  intro he
  have h := hν.plateau_limit_lower hF ha hl ⟨0,N.pos⟩
  rw [he, integral_dirac] at h
  simp at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
