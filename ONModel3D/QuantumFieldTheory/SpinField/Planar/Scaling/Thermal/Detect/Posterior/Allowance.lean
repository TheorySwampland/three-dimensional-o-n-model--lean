module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Increase

/-!
# A normalized moment allowance for each site
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

variable {ι : Type} [Fintype ι] {F : ι → Observable} {d : ι → ℝ}

def level (β : ℝ) (s k : ℕ) (a : ℝ) (X : Observable) :=
  ∫ ω, power k (a⁻¹ • X) ω ∂(freeCube β s).toMeasure

def Allowed (β : ℝ) (s k : ℕ) (B : ℝ) (F : ι → Observable) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (∑ i, d i) ≤ B ∧ ∀ i, level β s k (d i) (F i) ≤ 1

theorem level_nonneg (s k : ℕ) (a : ℝ) (X : Observable) :
    0 ≤ level β s k a X := integral_nonneg (power_nonneg _ _)

theorem level_scale (s k : ℕ) (a z : ℝ) (X : Observable) :
    level β s k (a*z) X = (Real.sqrt |z⁻¹|)^k * level β s k a X := by
  rw [level, mul_comm, mul_inv, ← smul_smul, power_mul, level]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem level_raise (hk : 2 ≤ k) (s : ℕ) (a : ℝ) (X : Observable) :
    level β s k (a*(1 + level β s k a X)) X ≤ 1 := by
  let z := 1 + level β s k a X
  have hz : 1 ≤ z := le_add_of_nonneg_right (level_nonneg ..)
  have hz' := zero_lt_one.trans_le hz
  rw [level_scale, abs_of_pos (inv_pos.mpr hz')]
  have hl : Real.sqrt z⁻¹ ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hz)
  calc
    _ ≤ (Real.sqrt z⁻¹)^2 * level β s k a X := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hl hk) (level_nonneg ..)
    _ ≤ 1 := by
      rw [Real.sq_sqrt (inv_nonneg.mpr hz'.le), inv_mul_le_iff₀ hz', mul_one]
      exact le_add_of_nonneg_left zero_le_one

theorem allow (hk : 2 ≤ k) (hd : ∀ i, 0 < d i) (hD : (∑ i, d i) ≤ A)
    (hB : ∑ i, d i * level β s k (d i) (F i) ≤ B) :
    Allowed β s k (A+B) F := by
  refine ⟨fun i => d i * (1 + level β s k (d i) (F i)),
    fun i => mul_pos (hd i) (add_pos_of_pos_of_nonneg zero_lt_one (level_nonneg ..)), ?_,
    fun _ => level_raise hk _ _ _⟩
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  exact add_le_add hD hB

theorem allow_first [Nonempty ι] (hF : ∀ i, IsBoundedObservable (F i))
    (hB : (∫ ω, ∑ i, |F i ω| ∂(freeCube β s).toMeasure) ≤ B) :
    Allowed β s 2 (1+B) F := by
  let a := (Fintype.card ι:ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine allow (d := fun _ => a) le_rfl (fun _ => ha) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_inv_cancel₀ (by positivity : (Fintype.card ι:ℝ) ≠ 0)).le
  · have he (i : ι) : a * level β s 2 a (F i) = ∫ ω, |F i ω| ∂(freeCube β s).toMeasure := by
      rw [level]
      simp only [power, Real.sq_sqrt (abs_nonneg _)]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr ha), integral_const_mul, mul_inv_cancel_left₀ ha.ne']
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => ((hF i).integrable _).abs)] at hB
    exact hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
