module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Gaussian
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Sparse
import Mathlib.Tactic.Linarith

/-! The expected covariance of the signs along an axis, given the orthogonal
projection, decays like a stretched exponential. One constant serves all
states selected by a field of bounded strength whose mean has a component of
at least a given size along the axis,
continuity/scalar-variance/projection.md (1) and field.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

/-- The conditional covariance of the signs along `u` at the projection of `σ`. -/
def frozenCovariance (β : ℝ) (e : Spin N) (H : ℝ) (u : Spin N) (σ : SpinConfiguration N)
    (x y : Site) : ℝ := signCovariance β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ) x y

theorem IsSelectedState.mean_eq (hν : IsSelectedState β e H ν) :
    ∃ m : ℝ, 0 ≤ m ∧ magnetization ν = m • e.val := by
  rcases hν.strength.eq_or_lt with h0 | hH
  · exact ⟨_, (spontaneousMagnetization_mem_Icc N β).1, hν.mean h0.symm⟩
  · exact ⟨_, (spontaneousMagnetization_mem_Icc N β).1.trans
      (spontaneousMagnetization_le hH hν.stationary hν.gibbs),
      magnetization_direction hH hν.stationary hν.gibbs⟩

/-- A positive mean along the axis fixes the sign of the field along it. -/
theorem IsSelectedState.axis_pos (hν : IsSelectedState β e H ν)
    (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) : 0 < ⟪e.val, u.val⟫_ℝ := by
  obtain ⟨m, hm, he⟩ := hν.mean_eq
  rw [he, real_inner_smul_right, real_inner_comm] at hu
  exact lt_of_not_ge fun h => hu.not_ge (mul_nonpos_of_nonneg_of_nonpos hm h)

theorem inner_magnetization_le (ν : ProbabilityMeasure (SpinConfiguration N)) (u : Spin N) :
    ⟪u.val, magnetization ν⟫_ℝ ≤ 1 := by
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_eq_of_mem_sphere, one_mul]
  exact norm_magnetization_le_one ν

theorem measurable_frozenCovariance (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) (u : Spin N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N => frozenCovariance β e H u σ x y := by
  have h {F : (Site → Bool) → ℝ} (hF : Continuous F) :=
    measurable_integral_state (J := fun σ : SpinConfiguration N => bond β (amplitude u σ))
      (g := fun σ => site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ))
      (fun σ => bond_nonneg hβ fun x => (amplitude_mem u σ x).1)
      (fun _ => ((measurable_amplitude u _).mul (measurable_amplitude u _)).const_mul _)
      (fun x => (measurable_amplitude u x).const_mul _) hF
  exact (h ((continuous_sign x).mul (continuous_sign y))).sub
    ((h (continuous_sign x)).mul (h (continuous_sign y)))

theorem frozenCovariance_mem (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) (u : Spin N)
    (σ : SpinConfiguration N) (x y : Site) : frozenCovariance β e H u σ x y ∈ Set.Icc (0:ℝ) 2 :=
  ⟨signCovariance_nonneg hβ (fun z => (amplitude_mem u σ z).1) x y,
    signCovariance_le hβ (fun z => (amplitude_mem u σ z).1) x y⟩

/-- Stretched exponential decay of the expected conditional covariance of the
signs, uniform in the state, the field and the axis. -/
theorem exists_covariance_decay (N : ℕ+) (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (H₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ν : ProbabilityMeasure (SpinConfiguration N)) (e u : Spin N) (H : ℝ),
      IsSelectedState β e H ν → H ≤ H₀ → m ≤ ⟪u.val, magnetization ν⟫_ℝ → ∀ x y : Site,
        (∫ σ, frozenCovariance β e H u σ x y ∂ν.toMeasure) ≤
          9 * Real.exp (-(c * dist x y ^ (1/4 : ℝ))) := by
  obtain ⟨K, hK, hs⟩ := exists_signal N hβ
  obtain ⟨δ, hδ, hsp⟩ := exists_sparse N hβ.le H₀
  obtain ⟨c, hc, h⟩ := exists_decay hβ hm hK hδ
  refine ⟨c, hc, fun ν e u H hν hH hu x y => ?_⟩
  have hp := hν.axis_pos (hm.trans_le hu)
  exact h ν.toMeasure (amplitude u) _ _ (mul_nonneg hν.strength hp.le)
    ⟨hu, inner_magnetization_le ν u⟩ (hs ν e u H hν hp.le)
    (hsp ν e u H hν.strength hH hν.gibbs) x y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
