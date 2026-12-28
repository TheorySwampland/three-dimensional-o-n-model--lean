module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Difference

/-!
# Decay of the limit kernel at large distances

The same lattice correlation is read at two proportional spacings. One
bound for a compact set of configurations then gives the exact power of
the size for every large configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Current.Lattice.Bound (IsLimit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {α : ℕ → Spacing} {G : Mixed}
    {n : ℕ} {i : Fin 3}

/-- One bond and spins. -/
def single_label (i : Fin 3) (l : Fin n → Fin 2) : Fin (n + 1) → Label :=
  Fin.cons (vector i) (spin ∘ l)

theorem correlation_single (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : Spacing) (i : Fin 3) (l : Fin n → Fin 2) (p : Fin (n + 1) → Site) :
    latticeCorrelation ν (observable z) a (single_label i l) p =
      a.val⁻¹ ^ 2 * (z a).val ^ n *
        ∫ σ, Current.bond betaChi i (p 0) σ * ∏ k, (σ (p k.succ)).val (l k) ∂ν.toMeasure := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h₁ : observable z a (vector i) (p 0) σ = a.val⁻¹ ^ 2 * Current.bond betaChi i (p 0) σ := by
    simp [observable, vector, QFTInfra.CFT.axis, Pi.single_apply]
  have h₂ (k : Fin n) : observable z a (spin (l k)) (p k.succ) σ =
      (z a).val * (σ (p k.succ)).val (l k) := by
    simp [observable, spin, spinValue, Pi.single_apply]
  change ∏ k, observable z a (single_label i l k) (p k) σ = _
  rw [Fin.prod_univ_succ]
  change observable z a (vector i) (p 0) σ * ∏ k : Fin n, observable z a (spin (l k)) (p k.succ) σ = _
  simp only [h₁, h₂, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem correlation_units (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    {a b R : Spacing} (h : a.val = R.val * b.val) (i : Fin 3) (l : Fin n → Fin 2)
    (p : Fin (n + 1) → Site) :
    latticeCorrelation ν (observable z) a (single_label i l) p =
      R.val⁻¹ ^ 2 * ((z a).val / (z b).val) ^ n *
        latticeCorrelation ν (observable z) b (single_label i l) p := by
  have hz : (z b).val ≠ 0 := ne_of_gt (z b).property
  rw [correlation_single, correlation_single, h, div_pow]
  field_simp

theorem unit_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {β : ℕ → Spacing} {ρ : Spacing}
    (hα : Vanishing α) (hβ : Vanishing β) (hr : ∀ k, (β k).val = ρ.val * (α k).val) (n : ℕ) :
    Tendsto (fun k => ((z (β k)).val / (z (α k)).val) ^ n) atTop (𝓝 ((ρ.val ^ (-Δ)) ^ n)) := by
  have hρ : 0 < ρ.val := ρ.property
  have h₁ := ((Real.continuous_sqrt.tendsto _).comp (unit_ratio hν hS h hα hβ hr))
  have h₂ : Real.sqrt (ρ.val ^ (-2 * Δ)) = ρ.val ^ (-Δ) := by
    rw [show -2 * Δ = -Δ + -Δ by ring, Real.rpow_add hρ,
      Real.sqrt_mul_self (Real.rpow_nonneg hρ.le _)]
  rw [h₂] at h₁
  refine (h₁.congr fun k => ?_).pow n
  exact Real.sqrt_sq (div_nonneg (le_of_lt (z (β k)).property) (le_of_lt (z (α k)).property))

/-- The exact power of the size of the configuration. -/
theorem limit_growth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) (hα : Vanishing α)
    (hG : IsLimit ν z α G) (i : Fin 3) (l : Fin n → Fin 2) {x : Config 2 (n + 1)}
    (hx : Function.Injective x) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Spacing, |G (n + 1) (single_label i l) (R.val • x)| ≤
      C * (R.val⁻¹ ^ 2 * (R.val ^ (-Δ)) ^ n) := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Stress.Fixed.Construction.isOpen_injective_config (n + 1)).mem_nhds hx)
  obtain ⟨C, hC, hc⟩ := Current.Lattice.Bound.differences_bound hν hS h ht (single_label i l) []
    (isCompact_closedBall x ε) fun y hy => hb hy
  refine ⟨C, hC, fun R => ?_⟩
  have hR : 0 < R.val := R.property
  let β : ℕ → Spacing := fun k => ⟨(α k).val / R.val, div_pos (α k).property hR⟩
  have hβ : Vanishing β := by
    change Tendsto (fun k => (α k).val / R.val) atTop (𝓝 0)
    simpa using Tendsto.div_const (show Tendsto (fun k => (α k).val) atTop (𝓝 0) from hα) R.val
  have hαβ (k : ℕ) : (α k).val = R.val * (β k).val := (mul_div_cancel₀ _ hR.ne').symm
  have hx' : Function.Injective (R.val • x) := fun j k hjk =>
    hx (smul_right_injective _ hR.ne' hjk)
  let p (k : ℕ) : Fin (n + 1) → Site := Scaling.Collision.cell (α k) ∘ (R.val • x)
  have hp : Tendsto (fun k => Stress.position (α k) ∘ p k) atTop (𝓝 (R.val • x)) :=
    Current.Lattice.Bound.tendsto_cell hα tendsto_const_nhds
  have hp' : Tendsto (fun k => Stress.position (β k) ∘ p k) atTop (𝓝 x) := by
    have h₁ := hp.const_smul R.val⁻¹
    rw [inv_smul_smul₀ hR.ne'] at h₁
    refine h₁.congr fun k => ?_
    funext j m
    simp only [Pi.smul_apply, Function.comp_apply, Stress.position, smul_eq_mul, hαβ k]
    rw [← mul_assoc, inv_mul_cancel_left₀ hR.ne']
  have hl := (hG.tendsto (single_label i l) hx' hp).abs
  have hu : Tendsto (fun k => R.val⁻¹ ^ 2 * ((z (α k)).val / (z (β k)).val) ^ n * C) atTop
      (𝓝 (R.val⁻¹ ^ 2 * (R.val ^ (-Δ)) ^ n * C)) :=
    ((unit_power hν hS h hβ hα hαβ n).const_mul _).mul_const C
  rw [mul_comm C]
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hβ).eventually hc,
    hp'.eventually (Metric.closedBall_mem_nhds x hε)] with k h₁ h₂
  have h₃ : 0 ≤ R.val⁻¹ ^ 2 * ((z (α k)).val / (z (β k)).val) ^ n :=
    mul_nonneg (by positivity)
      (pow_nonneg (div_nonneg (le_of_lt (z (α k)).property) (le_of_lt (z (β k)).property)) n)
  rw [correlation_units ν z (hαβ k), abs_mul, abs_of_nonneg h₃]
  exact mul_le_mul_of_nonneg_left (h₁ _ h₂) h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
