module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Numerator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite measurements varying along the two-band precision path
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

structure Experiment (Ω I : Type) [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [Fintype I] where
  prior : ProbabilityMeasure Ω
  signal : Ω → Table I
  selector : I → Bool
  continuous : Continuous signal

namespace Experiment

variable (P : Experiment Ω I) {U : Ω → ℝ}

def column (i : I) (ω : Ω) := P.signal ω i

def attach (U : Ω → ℝ) (i : I) (ω : Ω) := U ω * P.column i ω

def drive (t : ℝ) (ω : Ω) : Table I :=
  fun i => amplitude P.selector t i * P.column i ω

def weight (t : ℝ) (z : Table I) (ω : Ω) := likelihood (P.drive t ω) z

def read (U : Ω → ℝ) (t : ℝ) (z : Table I) :=
  ∫ ω, U ω * P.weight t z ω ∂P.prior.toMeasure

def mass (t : ℝ) (z : Table I) := P.read 1 t z

theorem continuous_column (i : I) : Continuous (P.column i) :=
  (continuous_apply _).comp P.continuous

theorem continuous_attach (hU : Continuous U) (i : I) : Continuous (P.attach U i) :=
  hU.mul (P.continuous_column i)

theorem joint : Continuous (fun p : ℝ × Ω => P.drive p.1 p.2) :=
  continuous_pi fun i => ((continuous_amplitude P.selector i).comp continuous_fst).mul
    ((P.continuous_column i).comp continuous_snd)

theorem continuous_drive (t : ℝ) : Continuous (P.drive t) :=
  P.joint.comp (continuous_const.prodMk continuous_id)

theorem continuous_weight (t : ℝ) (z : Table I) : Continuous (P.weight t z) :=
  Gaussian.likelihood_continuous.comp ((P.continuous_drive t).prodMk continuous_const)

theorem read_integrable (hU : Continuous U) (t : ℝ) (z : Table I) :
    Integrable (fun ω => U ω * P.weight t z ω) P.prior.toMeasure :=
  (hU.mul (P.continuous_weight t z)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous_read (hU : Continuous U) :
    Continuous (fun p : ℝ × Table I => P.read U p.1 p.2) := by
  let X (p : ℝ × Table I) (ω : Ω) := U ω * P.weight p.1 p.2 ω
  have hc : Continuous (Function.uncurry X) := by
    have hv : Continuous (fun p : (ℝ × Table I) × Ω => (P.drive p.1.1 p.2,p.1.2)) :=
      (P.joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)
    exact (hU.comp continuous_snd).mul (Gaussian.likelihood_continuous.comp hv)
  simpa only [Measure.restrict_univ,X,read] using continuous_parametric_integral_of_continuous
    (μ := P.prior.toMeasure) (f := X) hc isCompact_univ

theorem continuous_mass :
    Continuous (fun p : ℝ × Table I => P.mass p.1 p.2) := P.continuous_read continuous_const

theorem mass_eq (t : ℝ) (z : Table I) :
    P.mass t z = ∫ ω, P.weight t z ω ∂P.prior.toMeasure := by
  simp only [mass,read,Pi.one_apply,one_mul]

theorem mass_pos (t : ℝ) (z : Table I) : 0 < P.mass t z := by
  rw [P.mass_eq]
  have hi : Integrable (P.weight t z) P.prior.toMeasure :=
    (P.continuous_weight t z).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (ω : Ω) : 0 < P.weight t z ω := Gaussian.likelihood_pos _ _
  have he : Function.support (P.weight t z) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hp ω).ne'
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le) hi, he,measure_univ]
  exact zero_lt_one

theorem one_attach (i : I) : P.attach 1 i = P.column i := by
  funext ω
  simp only [attach,Pi.one_apply,one_mul]

theorem dot_bound (x z : Table I) :
    |x ⬝ᵥ z| ≤ Fintype.card I * (‖x‖ * ‖z‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i : I) (_ : i ∈ Finset.univ) : |x i * z i| ≤ ‖x‖ * ‖z‖ := by
    rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm z i) (norm_nonneg _) (norm_nonneg _)
  simpa only [Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ he

theorem weight_bound (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ z ω,
      major (-C) z ≤ P.weight t z ω ∧ P.weight t z ω ≤ major C z := by
  obtain ⟨A,hA⟩ := (hK.prod (isCompact_univ (X := Ω))).exists_bound_of_continuousOn
    P.joint.continuousOn
  let B := |A|
  have hb : 0 ≤ B := abs_nonneg _
  refine ⟨Fintype.card I * (B+B^2),by positivity,fun t ht z ω => ?_⟩
  let v := P.drive t ω
  have hv : ‖v‖ ≤ B := (hA (t,ω) ⟨ht,Set.mem_univ _⟩).trans (le_abs_self _)
  have he : |v ⬝ᵥ z - (v ⬝ᵥ v)/2| ≤ Fintype.card I * (B+B^2) * (1+‖z‖) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₁ := (dot_bound v z).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hv (norm_nonneg z)) (Nat.cast_nonneg _))
    have h₂ := (dot_bound v v).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hv hv (norm_nonneg _) hb) (Nat.cast_nonneg _))
    refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    rw [mul_assoc (Fintype.card I : ℝ) (B+B^2),mul_div_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [hb,sq_nonneg B,mul_nonneg (sq_nonneg B) (norm_nonneg z)])
      (Nat.cast_nonneg _)
  unfold major weight Gaussian.likelihood
  rw [neg_mul,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp he

theorem read_measurable (hU : Continuous U) (t : ℝ) : Measurable (P.read U t) :=
  ((P.continuous_read hU).comp (continuous_const.prodMk continuous_id)).measurable

theorem read_tame (hK : IsCompact K) (hU : Continuous U) : Tame K (P.read U) := by
  obtain ⟨C,hC,h⟩ := P.weight_bound hK
  obtain ⟨B,hB⟩ := (isCompact_univ (X := Ω)).exists_bound_of_continuousOn hU.continuousOn
  refine ⟨fun t _ => P.read_measurable hU t,|B|+C,by positivity,fun t ht z => ?_⟩
  have hb (ω : Ω) : |U ω * P.weight t z ω| ≤ major (|B|+C) z := by
    rw [abs_mul,abs_of_pos (show 0 < P.weight t z ω from Gaussian.likelihood_pos _ _),
      ← major_mul]
    have hu := ((hB ω (Set.mem_univ _)).trans (le_abs_self B)).trans
      (major_lower (abs_nonneg _) z)
    rw [Real.norm_eq_abs] at hu
    exact mul_le_mul hu (h t ht z ω).2 (Gaussian.likelihood_pos _ _).le (Real.exp_pos _).le
  unfold read
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (P.read_integrable hU t z).abs (integrable_const _) hb

theorem mass_bounds (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ z,
      major (-C) z ≤ P.mass t z ∧ P.mass t z ≤ major C z := by
  obtain ⟨C,hC,h⟩ := P.weight_bound hK
  refine ⟨C,hC,fun t ht z => ?_⟩
  have hi : Integrable (P.weight t z) P.prior.toMeasure :=
    (P.continuous_weight t z).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [P.mass_eq]
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const _) hi (fun ω => (h t ht z ω).1)
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const _) (fun ω => (h t ht z ω).2)

theorem power_tame (hK : IsCompact K) (d : ℝ) : Tame K (fun t z => P.mass t z ^ d) := by
  obtain ⟨C,hC,h⟩ := P.mass_bounds hK
  refine ⟨fun t _ => (P.read_measurable (U := 1) continuous_const t).pow_const d,
    C * |d|,by positivity,fun t ht z => ?_⟩
  have hp := P.mass_pos t z
  rw [abs_of_pos (Real.rpow_pos_of_pos hp d),Real.rpow_def_of_pos hp,major,
    Real.exp_le_exp]
  have hl : |Real.log (P.mass t z)| ≤ C * (1+‖z‖) := by
    obtain ⟨hu,hv⟩ := h t ht z
    unfold major at hu hv
    rw [neg_mul] at hu
    exact abs_le.mpr ⟨(Real.le_log_iff_exp_le hp).mpr hu,(Real.log_le_iff_le_exp hp).mpr hv⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg d)).trans_eq (by ring)

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
