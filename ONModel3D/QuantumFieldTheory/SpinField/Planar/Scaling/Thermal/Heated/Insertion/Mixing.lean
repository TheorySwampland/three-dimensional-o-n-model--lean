module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import MaximalCorrelation.Bound

/-! Predictions of a centered observable decay on large walls at one rate
for every temperature of the band. Each mirror is bounded by the maximal
correlation of two boxes, and one family of parallel mirrors controls the
closed wall. The observable enters through its second moment only and no
bound on the correlation length is used. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Shell
open Detect (Row prediction)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal covariance_sq_le maximal_correlation_bound_explicit)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {β B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r h : ℕ}

private theorem reflect_near (h : ℕ) {z : Site} (hz : z ∈ box r) :
    axisReflection 2 (2 * h) z ∈ Metric.closedBall (Pi.single 2 (2 * h : ℤ) : Site) (r : ℝ) := by
  have hz' := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)).mp (mem_box_norm.mp hz)
  rw [Metric.mem_closedBall,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)).mpr fun i => ?_
  by_cases hi : i = 2
  · subst i
    have he : (axisReflection 2 (2 * h) z - (Pi.single 2 (2 * h : ℤ) : Site)) 2 = -z 2 := by
      simp [axisReflection]
    rw [he,norm_neg]
    exact hz' 2
  have he : (axisReflection 2 (2 * h) z - (Pi.single 2 (2 * h : ℤ) : Site)) i = z i := by
    simp [axisReflection,hi]
  rw [he]
  exact hz' i

private theorem reflect_local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : Continuous X) (hs : DependsOn X (box r : Set Site)) (h : ℕ) :
    IsLocalL2 ν.toMeasure (Metric.closedBall (Pi.single 2 (2 * h : ℤ) : Site) r)
      (fun σ => X (σ ∘ axisReflection 2 (2 * h))) := by
  have hc : Continuous fun σ : SpinConfiguration 2 => X (σ ∘ axisReflection 2 (2 * h)) :=
    hX.comp (continuous_pi fun x => continuous_apply _)
  exact ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
    fun _ _ he => hs fun _ hz => he _ (reflect_near h hz)⟩

private theorem center_local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : Continuous X) (hs : DependsOn X (box r : Set Site)) :
    IsLocalL2 ν.toMeasure (Metric.closedBall (0 : Site) r) X :=
  ⟨hX.measurable,hX.memLp_of_hasCompactSupport (.of_compactSpace _),
    fun _ _ he => hs fun z hz => he z (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact mem_box_norm.mp hz)⟩

private theorem variance_bound {Y : Observable} (hY : MemLp Y 2 ν.toMeasure)
    (hB : ∫ σ, Y σ^2 ∂ν.toMeasure ≤ B^2) : variance Y ν.toMeasure ≤ B^2 :=
  (variance_le_expectation_sq hY.aestronglyMeasurable).trans hB

private theorem reflect_second (hν : Row β ν) (hX : Continuous X) (h : ℕ) :
    ∫ σ, X (σ ∘ axisReflection 2 (2 * h))^2 ∂ν.toMeasure = ∫ σ, X σ^2 ∂ν.toMeasure := by
  have hp := (Normal.axis 2).mirror_preserving hν.reflected (2 * h : ℤ)
  have he := integral_map (φ := fun σ : SpinConfiguration 2 => σ ∘ (Normal.axis 2).mirror (2 * h : ℤ))
    hp.aemeasurable (f := fun σ => X σ^2) (hX.pow 2).aestronglyMeasurable
  rw [hp.map_eq] at he
  rw [he]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hm : (Normal.axis 2).mirror (2 * h : ℤ) = axisReflection 2 (2 * h) :=
    Normal.axis_mirror 2 (2 * h : ℤ)
  exact congrArg (fun θ : Site → Site => X (σ ∘ θ)^2) hm.symm

/-- One mirror at a distance comparable to the box or larger. -/
theorem mirror_pair (hν : Row β ν) (hr : 1 ≤ r) (hh : 2 * r ≤ h) (hX : Continuous X)
    (hs : DependsOn X (box r : Set Site)) (hB : ∫ σ, X σ^2 ∂ν.toMeasure ≤ B^2)
    (hm : ∫ σ, X σ ∂ν.toMeasure = 0) :
    (h : ℝ) * ∫ σ, X σ * X (σ ∘ axisReflection 2 (2 * h)) ∂ν.toMeasure ≤ 400 * r * B^2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hh' : 2 * (r : ℝ) ≤ h := by exact_mod_cast hh
  have hpos : (0 : ℝ) < h := by linarith only [hr',hh']
  have hx := center_local ν hX hs
  have hy := reflect_local ν hX hs h
  have h₁ := variance_bound hx.memLp hB
  have h₂ := variance_bound hy.memLp ((reflect_second hν hX h).trans_le hB)
  have hv : Real.sqrt (variance X ν.toMeasure *
      variance (fun σ => X (σ ∘ axisReflection 2 (2 * h))) ν.toMeasure) ≤ B^2 :=
    Real.sqrt_le_iff.mpr ⟨sq_nonneg _,by
      rw [sq (B^2)]
      exact mul_le_mul h₁ h₂ (variance_nonneg _ _) (sq_nonneg _)⟩
  have hc : covariance X (fun σ => X (σ ∘ axisReflection 2 (2 * h))) ν.toMeasure =
      ∫ σ, X σ * X (σ ∘ axisReflection 2 (2 * h)) ∂ν.toMeasure := by
    rw [covariance_eq_sub hx.memLp hy.memLp,hm,zero_mul,sub_zero]
    rfl
  rw [← hc]
  by_cases hd : 4 * (1 + (r : ℝ)) ≤ 2 * h
  · have hdist : dist (0 : Site) (Pi.single 2 (2 * h : ℤ)) = 2 * h := by
      rw [dist_zero_left,Pi.norm_single,Int.norm_eq_abs]
      push_cast
      exact abs_of_nonneg (by positivity)
    have hu := maximal_correlation_bound_explicit (Spin 2) ν.toMeasure hν.reflected
      0 (Pi.single 2 (2 * h : ℤ)) r r (by rwa [max_self,hdist]) _ _ hx hy
    rw [hdist,Real.sqrt_mul_self (by positivity)] at hu
    have hu' := (le_abs_self _).trans (hu.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    refine (mul_le_mul_of_nonneg_left hu' hpos.le).trans ?_
    have he : (h : ℝ) * (300 * (1 + (r : ℝ)) / (2 * h) * B^2) = 150 * (1+r) * B^2 := by
      field_simp
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr']) (sq_nonneg _)
  have hu := (le_abs_self _).trans (Real.abs_le_sqrt (covariance_sq_le hx.memLp hy.memLp))
  refine (mul_le_mul_of_nonneg_left (hu.trans hv) hpos.le).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [not_le.mp hd,hr']) (sq_nonneg _)

theorem mirror_decay (hν : Row β ν) (hr : 1 ≤ r) (hh : 2 * r ≤ h) (hB' : 0 ≤ B) (hX : Continuous X)
    (hs : DependsOn X (box r : Set Site)) (hB : ∫ σ, X σ^2 ∂ν.toMeasure ≤ B^2)
    (hm : ∫ σ, X σ ∂ν.toMeasure = 0) :
    (h : ℝ)^(1/2 : ℝ) * mirror ν X h ≤ 20 * ((r : ℝ)^(1/2 : ℝ) * B) := by
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,mirror,← Real.sqrt_mul (Nat.cast_nonneg h)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(mirror_pair hν hr hh hX hs hB hm).trans_eq ?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg r)]
  ring

/-- The constant is common to all rows, boxes and observables. -/
theorem decay : ∃ C : ℝ, 0 < C ∧
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ (r L : ℕ) (X : Observable) (B : ℝ), 1 ≤ r → 2 * r ≤ L → 0 ≤ B → Continuous X →
      DependsOn X (box r : Set Site) → ∫ σ, X σ^2 ∂ν.toMeasure ≤ B^2 → prediction β X r ≤ B →
      ∫ σ, X σ ∂ν.toMeasure = 0 → prediction β X L ≤ C * (((r : ℝ) / L)^(1/2 : ℝ) * B) := by
  obtain ⟨C,hC,ht⟩ := Detect.transfer Current.bounded_twist (p := 1/2) (by norm_num)
  refine ⟨C * 21,by positivity,fun β ν hν r L X B hr hL hB' hX hs hB hp hm => ?_⟩
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h := ht β ν hν r L X (20 * ((r : ℝ)^(1/2 : ℝ) * B)) hr hL hX hs (by positivity)
    fun h hh _ => mirror_decay hν hr hh hB' hX hs hB hm
  have hu : (L : ℝ)^(1/2 : ℝ) * prediction β X L ≤ C * 21 * ((r : ℝ)^(1/2 : ℝ) * B) := by
    refine h.trans ?_
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (r : ℝ)^(1/2 : ℝ))]
  rw [Real.div_rpow (Nat.cast_nonneg r) hl.le,div_mul_eq_mul_div,mul_div_assoc',
    le_div_iff₀ (by positivity),mul_comm (prediction β X L)]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
