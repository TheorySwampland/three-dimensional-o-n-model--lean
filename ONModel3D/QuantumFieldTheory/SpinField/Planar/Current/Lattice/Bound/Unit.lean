module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Row

/-!
# Predictions at every radius in physical units

At a radius of q lattice steps a bond current costs two inverse powers
of the physical radius. A spin costs one power γ above the magnetic
dimension. The bounds hold down to one lattice step, and at that step
they also control the largest value of the observable.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open StatisticalMechanics (updateLaw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ γ B A : ℝ} {X : Observable}

/-- The power of the nearest distance carried by a basic insertion. -/
@[expose] def power (γ : ℝ) : Base → ℝ
  | .inl _ => γ
  | .inr _ => 2

theorem prediction_le_sup (hX : IsBoundedObservable X) (h : ∀ σ, |X σ| ≤ A) (q : ℕ) :
    prediction X q ≤ A := by
  have hu (σ : SpinConfiguration 2) : |gibbsAverage (box (q - 1)) X σ| ≤ A := by
    simpa only [gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := X)
        (μ := (updateLaw betaChi (box (q - 1)) σ).toMeasure) (C := A)
        (Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (h τ))
  rw [prediction_wall hX.1]
  refine (integral_mono ((hX.gibbsAverage _).integrable _).abs (integrable_const A) hu).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- A two-power prediction bound in lattice units, read in physical units. -/
theorem scaled_prediction (a : Spacing) {q : ℕ} (hq : 1 ≤ q)
    (h : (q : ℝ) ^ 2 * prediction X q ≤ B) :
    prediction ((a.val⁻¹ ^ 2) • X) q ≤ B * (a.val * q) ^ (-2 : ℝ) := by
  have ha : 0 < a.val := a.property
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [prediction_smul, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  field_simp

theorem bond_point (hp : BoundedPrediction) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : Spacing) (z : Spacing → Spacing) (i : Fin 3),
      (∀ q : ℕ, 1 ≤ q → prediction (base z a (.inr i)) q ≤ A * (a.val * q) ^ (-2 : ℝ)) ∧
      ∀ σ, |base z a (.inr i) σ| ≤ A * a.val ^ (-2 : ℝ) := by
  obtain ⟨B, hB, hb⟩ := hp
  choose D hD using fun i : Fin 3 => (atom_local i).bounded.2
  let A := B + ∑ i, |D i|
  have hBA : B ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨A, hB.trans_le hBA, fun a z i => ⟨fun q hq => ?_, fun σ => ?_⟩⟩
  · exact scaled_prediction a hq ((hb q q le_rfl i).trans hBA)
  have ha : 0 < a.val := a.property
  have hDA : |atom i σ| ≤ A := (hD i σ).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left hB.le)))
  rw [base, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), mul_comm,
    Real.rpow_neg ha.le, Real.rpow_two, inv_pow]
  exact mul_le_mul_of_nonneg_right hDA (by positivity)

/-- The magnetic unit against the root-mean-square magnetization of a cube. -/
theorem magnetic_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hγ : Δ < γ) (hγ' : γ < 3 / 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a : Spacing in atBot, ∀ q : ℕ, 1 ≤ q → a.val * q ≤ 1 →
      (z a).val * Real.sqrt (boxSum ν q / (q : ℝ) ^ 3) ≤ L * (a.val * q) ^ (-γ) := by
  obtain ⟨L, hL, hl⟩ := SmallWindow.magnetic_row_bound hν hS h (p := 2 * γ)
    (by linarith only [hγ]) (by linarith only [hγ']) 1
  refine ⟨Real.sqrt L, Real.sqrt_pos.mpr hL, ?_⟩
  filter_upwards [hl] with a ha q hq hu
  have ha' : 0 < a.val := a.property
  have hz : 0 < (z a).val := (z a).property
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hu' : 0 < a.val * q := by positivity
  have hX : 0 ≤ boxSum ν q := Finset.sum_nonneg fun y _ => Threshold.twoPoint_nonneg hν y
  have hr := ha (a.val * q) 0 0 (box q) (le_mul_of_one_le_right ha'.le hq') hu fun y hy => by
    rw [sub_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (mem_box_norm.mp hy) ha'.le
  simp only [sub_zero, ← Finset.mul_sum] at hr
  change a.val ^ 3 * ((z a).val ^ 2 * boxSum ν q) ≤ _ at hr
  have he : (a.val * q) ^ (3 - 2 * γ) = (a.val * q) ^ 3 * ((a.val * q) ^ (-γ)) ^ 2 := by
    rw [← Real.rpow_natCast ((a.val * q) ^ (-γ)), ← Real.rpow_mul hu'.le,
      ← Real.rpow_natCast (a.val * q), ← Real.rpow_add hu']
    congr 1
    push_cast
    ring
  rw [he] at hr
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hL.le, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (hr.trans_eq ?_) (pow_pos ha' 3)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
