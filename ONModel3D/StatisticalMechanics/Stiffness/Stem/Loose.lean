module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.FreeOrder
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.SignDLR
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Mean
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Surface
import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signs along an axis resampled in a region with free boundary at frozen
projections. The result costs at most a factor exponential in the boundary, it
keeps the projections, and its two-point function of the axis is the product of
the amplitudes and the free two-point function, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement
open Color (amplitude)
open Sign (height upper Assignment)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β : ℝ} {Λ : Finset Site} {u : Spin N} {σ : SpinConfiguration N}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {x y : Site}

/-- The law of a configuration after the free resampling of the signs. -/
def looseLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨∑ b : Assignment Λ, (freeChance u β σ b).toNNReal • Measure.dirac (assign u σ b), by
    constructor
    rw [sum_apply]
    simp only [smul_apply, measure_univ, ← Finset.sum_smul]
    rw [← Real.toNNReal_sum_of_nonneg (fun b _ => (freeChance_pos u β σ b).le),
      sum_freeChance, Real.toNNReal_one, one_smul]⟩

/-- The conditional expectation under the free resampling. -/
def loose (u : Spin N) (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : ℝ := ∑ b : Assignment Λ, F (assign u σ b) * freeChance u β σ b

theorem integral_looseLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    ∫ τ, F τ ∂(looseLaw u β Λ σ).toMeasure = loose u β Λ F σ := by
  change ∫ τ, F τ ∂(∑ b : Assignment Λ,
    (freeChance u β σ b).toNNReal • Measure.dirac (assign u σ b)) = _
  rw [integral_finsetSum_measure (fun _ _ =>
    hF.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
    Real.coe_toNNReal _ (freeChance_pos _ _ _ _).le, smul_eq_mul, mul_comm]

theorem continuous_loose (u : Spin N) (β : ℝ) (Λ : Finset Site) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : Continuous (loose u β Λ F) :=
  continuous_finsetSum _ fun b _ => (hF.comp (continuous_assign u b)).mul (continuous_freeChance u β b)

theorem continuous_looseLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) :
    Continuous (looseLaw u β Λ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_looseLaw _ _ _ _ F.continuous]
  exact continuous_loose _ _ _ F.continuous

/-- A state with the signs along an axis resampled freely in a region. -/
def loosened (u : Spin N) (β : ℝ) (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  mixture (looseLaw u β Λ) (measurable_event_of_continuous (continuous_looseLaw u β Λ)) ν

theorem integral_loosened (u : Spin N) (β : ℝ) (Λ : Finset Site)
    (ν : ProbabilityMeasure (SpinConfiguration N)) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : ∫ σ, F σ ∂(loosened u β Λ ν).toMeasure = ∫ σ, loose u β Λ F σ ∂ν.toMeasure := by
  rw [loosened, integral_mixture _ _ hF]
  simp only [integral_looseLaw _ _ _ _ hF]

theorem abs_inner_spin_le (v w : Spin N) : |⟪v.val, w.val⟫_ℝ| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]

/-- The energies with free boundary and with the actual exterior. -/
theorem abs_energy_sub_free_le (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) :
    |∑ e ∈ incidentBonds Λ, freeBond u σ b e -
      Pressure.energy N (incidentBonds Λ) (assign u σ b)| ≤ (Frozen.crossing Λ).card := by
  rw [Pressure.energy_apply, ← Finset.sum_sub_distrib, Frozen.crossing, ← nsmul_one, ←
    Finset.sum_const, Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  unfold freeBond
  by_cases h : e.1 ∈ Λ ∧ target e ∈ Λ
  · rw [ite_eq_left h, sub_self, abs_zero]
    split <;> norm_num
  · rw [ite_eq_right h, zero_sub, abs_neg, bondValue_apply, ite_eq_left (by tauto)]
    exact abs_inner_spin_le _ _

theorem loose_le (hβ : 0 ≤ β) (u : Spin N) (Λ : Finset Site) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hF : ∀ σ, 0 ≤ F σ) :
    loose u β Λ F σ ≤ Real.exp (2 * β * (Frozen.crossing Λ).card) * update u β Λ F σ := by
  let c := β * (Frozen.crossing Λ).card
  have h1 (b : Assignment Λ) : freeFactor u β σ b ≤ Real.exp c * factor u β σ b := by
    rw [freeFactor_energy, factor_energy, ← Real.exp_add, ← mul_add]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ)
    linarith only [(abs_le.mp (abs_energy_sub_free_le u σ b)).2]
  have h2 (b : Assignment Λ) : factor u β σ b ≤ Real.exp c * freeFactor u β σ b := by
    rw [freeFactor_energy, factor_energy, ← Real.exp_add, ← mul_add]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ)
    linarith only [(abs_le.mp (abs_energy_sub_free_le u σ b)).1]
  have h3 : mass u β Λ σ ≤ Real.exp c * freeMass u β Λ σ := by
    rw [mass, freeMass, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => h2 b
  rw [loose, update, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hF _)
  rw [freeChance, QuantumFieldTheory.SpinField.Critical.Replacement.chance, ← mul_div_assoc,
    div_le_div_iff₀ (freeMass_pos _ _ _ _) (mass_pos _ _ _ _)]
  refine (mul_le_mul (h1 b) h3 (mass_pos _ _ _ _).le
    (mul_pos (Real.exp_pos _) (factor_pos _ _ _ _)).le).trans_eq ?_
  rw [show 2 * β * ((Frozen.crossing Λ).card : ℝ) = c + c by simp only [c]; ring, Real.exp_add]
  ring

theorem height_assign_in (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) (hx : x ∈ Λ) :
    height u (assign u σ b x) = DSS.sgn (b ⟨x, hx⟩) * amplitude u.val σ x := by
  rw [assign_in u σ b hx, height_flip, height_abs]
  rfl

/-- The pair energy of the inner bonds. -/
theorem hamiltonian_pairs (J : LatticeBond → ℝ) (b : ↥Λ → Bool) :
    DSS.hamiltonian (Local.pairs Λ J) 0 b = ∑ e ∈ incidentBonds Λ,
      if h : e.1 ∈ Λ ∧ target e ∈ Λ then J e * (DSS.sgn (b ⟨e.1, h.1⟩) * DSS.sgn (b ⟨target e, h.2⟩))
        else 0 := by
  simp only [DSS.hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Local.pairs,
    Finset.sum_mul]
  have h1 (i : ↥Λ) : ∑ j : ↥Λ, ∑ e ∈ incidentBonds Λ, (if e.1 = i.val ∧ target e = j.val then J e
      else 0) * DSS.sgn (b i) * DSS.sgn (b j) = ∑ e ∈ incidentBonds Λ, ∑ j : ↥Λ,
        (if e.1 = i.val ∧ target e = j.val then J e else 0) * DSS.sgn (b i) * DSS.sgn (b j) :=
    Finset.sum_comm
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e.1 ∈ Λ ∧ target e ∈ Λ
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨e.1, h.1⟩ : ↥Λ), Finset.sum_eq_single
      (⟨target e, h.2⟩ : ↥Λ)]
    · rw [ite_eq_left ⟨rfl, rfl⟩, mul_assoc]
    · intro j _ hj
      rw [ite_eq_right fun h' => hj (Subtype.ext h'.2.symm), zero_mul, zero_mul]
    · exact fun h' => (h' (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right fun h' => hi (Subtype.ext h'.1.symm), zero_mul, zero_mul]
    · exact fun h' => (h' (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hn : ¬ (e.1 = i.val ∧ target e = j.val) := fun h' =>
      h ⟨h'.1.symm ▸ i.property, h'.2.symm ▸ j.property⟩
    rw [ite_eq_right hn, zero_mul, zero_mul]

theorem exists_freeFactor (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ↥Λ → Bool, freeFactor u β σ b =
      K * DSS.mass (Local.pairs Λ (Frozen.bond β (amplitude u.val σ))) 0 b := by
  refine ⟨Real.exp (β * ∑ e ∈ incidentBonds Λ, if e.1 ∈ Λ ∧ target e ∈ Λ then
    ⟪projection u σ e.1, projection u σ (target e)⟫_ℝ else 0), Real.exp_pos _, fun b => ?_⟩
  rw [freeFactor_energy, DSS.mass, ← Real.exp_add, hamiltonian_pairs, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  unfold freeBond
  by_cases h : e.1 ∈ Λ ∧ target e ∈ Λ
  · rw [ite_eq_left h, ite_eq_left h, dite_eq_left h, bond_assign, height_assign_in u σ b h.1,
      height_assign_in u σ b h.2, Frozen.bond]
    ring
  · rw [ite_eq_right h, ite_eq_right h, dite_eq_right h, mul_zero, add_zero]

/-- The two-point function of the axis after the free resampling. -/
theorem loose_pair (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    loose u β Λ (fun τ => height u (τ x) * height u (τ y)) σ =
      amplitude u.val σ x * amplitude u.val σ y * freeBox β Λ (amplitude u.val σ) x y := by
  obtain ⟨K, hK, h⟩ := exists_freeFactor u β Λ σ
  rw [freeBox_in β _ hx hy, DSS.correlation, DSS.average, loose]
  have hc (b : ↥Λ → Bool) : freeChance u β σ b =
      DSS.mass (Local.pairs Λ (Frozen.bond β (amplitude u.val σ))) 0 b /
        DSS.part (Local.pairs Λ (Frozen.bond β (amplitude u.val σ))) 0 := by
    simp only [freeChance, freeMass, h]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hK.ne']
    exact congrArg _ (Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
      fun _ _ => rfl)
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) fun b _ => ?_
  rw [hc, height_assign_in u σ b hx, height_assign_in u σ b hy]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
