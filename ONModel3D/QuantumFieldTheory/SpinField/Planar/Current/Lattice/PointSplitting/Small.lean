module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Own
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Transfer

/-!
# A uniform bound for the residual and a countable list of readings

The start bound and the quadratic transfer control the pair minus the bonds
along its direction at all larger radii. At each ratio one pair realizes the
explicit limits of finitely many readings up to a prescribed error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Stress.Fixed.Gap
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ C B : ℝ}

theorem direction_component (ξ : Site) (i : Fin 3) : |direction ξ i| ≤ 1 :=
  (norm_le_pi_norm (direction ξ) i).trans (direction_le ξ)

/-- The inverse square bound of the residual at all radii. -/
theorem residual_bound (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hq : QuadraticTransfer) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ ξ : Site, N ≤ reach ξ → ∀ k : ℕ, 16 * reach ξ ≤ k →
      (k : ℝ) ^ 2 * prediction (residual ν ξ (direction ξ)) k ≤ D := by
  obtain ⟨C₀, hC₀, N₀, h₀⟩ := hq.residual
  obtain ⟨A, hA, ha⟩ := start hi.free hi.raw hi.limit hi.twist hB
  obtain ⟨N₁, h₁⟩ := eventually_atTop.mp ha
  obtain ⟨E, hE, N₂, h₂⟩ := middle_prediction hi.twist hi.bond
  refine ⟨C₀ * (256 * A + 3 * E), by positivity, max (max N₀ N₁) (max N₂ 1), ?_⟩
  intro ξ hξ k hk
  have hn₀ : N₀ ≤ reach ξ := (le_max_left _ _).trans ((le_max_left _ _).trans hξ)
  have hn₁ : N₁ ≤ reach ξ := (le_max_right _ _).trans ((le_max_left _ _).trans hξ)
  have hn₂ : N₂ ≤ reach ξ := (le_max_left _ _).trans ((le_max_right _ _).trans hξ)
  have hr : 1 ≤ reach ξ := (le_max_right _ _).trans ((le_max_right _ _).trans hξ)
  refine (h₀ ν ξ (direction ξ) (16 * reach ξ) (by omega) (by omega) k hk).trans
    (mul_le_mul_of_nonneg_left ?_ hC₀.le)
  have hp := h₁ _ hn₁ ξ rfl (16 * reach ξ) (by omega)
  have hc := centered_prediction (fun i => h₂ ξ hn₂ i (16 * reach ξ) (by omega)) (direction ξ)
  have hs : (∑ i, |direction ξ i|) * E ≤ 3 * E := by
    refine mul_le_mul_of_nonneg_right ?_ hE.le
    exact (Finset.sum_le_sum fun i _ => direction_component ξ i).trans_eq (by simp)
  have ht := mul_le_mul_of_nonneg_left (prediction_sub_le (pair_bounded ν ξ)
    (centered_bounded ξ (direction ξ)) (16 * reach ξ)) (sq_nonneg (((16 * reach ξ : ℕ) : ℝ)))
  refine ht.trans ?_
  rw [mul_add]
  refine add_le_add ?_ (hc.trans hs)
  push_cast
  linarith only [hp]

/-- A word of spins at one point of a dense sequence of configurations. -/
abbrev Item : Type := Σ m : ℕ, (Fin m → Fin 2) × ℕ

def Item.config (p : Item) : Config 2 p.1 := TopologicalSpace.denseSeq (Config 2 p.1) p.2.2

/-- The reading of the residual at the ratio κ + 1. -/
def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (ξ : Site)
    (κ : ℕ) (p : Item) : ℝ :=
  let n := (κ + 1) * reach ξ
  (n : ℝ) ^ 2 * pairing ν (residual ν ξ (direction ξ))
    (spinWord z (mesh n) p.2.1 (Stencil.site (mesh n) ∘ p.config))

/-- Its limit for long pairs with direction v. -/
def value (K : Kernel 2) (G : Mixed) (Δ B : ℝ) (κ : ℕ) (v : Point 2) (p : Item) : ℝ :=
  narrow K Δ B κ v p.2.1 p.config - spread G v (((κ : ℝ) + 1)⁻¹ • v) p.2.1 p.config

/-- Among infinitely many lengths one pair is close to its limits. -/
theorem exists_close (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (κ : ℕ) {P : Site → Prop} (hP : ∀ N : ℕ, ∃ ξ, N ≤ reach ξ ∧ P ξ) :
    ∃ (ξ : Site) (v : Point 2), κ + 1 ≤ reach ξ ∧ P ξ ∧ radius v = 1 ∧
      ∀ p : Item, Encodable.encode p ≤ κ →
        Function.Injective (Fin.cons 0 (Fin.cons (((κ : ℝ) + 1)⁻¹ • v) p.config) :
          Config 2 (p.1 + 2)) →
        |reading ν z ξ κ p - value K G Δ B κ v p| ≤ ((κ : ℝ) + 1)⁻¹ := by
  choose ξ hξ hp using hP
  have hr : Tendsto (fun j => radius (displacement (ξ j))) atTop atTop :=
    radius_atTop (tendsto_atTop_mono hξ tendsto_id)
  obtain ⟨v, hv, φ, hφ, hd⟩ := direction_subseq hr
  have hr' := hr.comp hφ.tendsto_atTop
  have hfin : {p : Item | Encodable.encode p ≤ κ}.Finite :=
    (Set.finite_le_nat κ).preimage Encodable.encode_injective.injOn
  have hall : ∀ᶠ j in atTop, ∀ p ∈ {p : Item | Encodable.encode p ≤ κ},
      Function.Injective (Fin.cons 0 (Fin.cons (((κ : ℝ) + 1)⁻¹ • v) p.config) :
        Config 2 (p.1 + 2)) →
      |reading ν z (ξ (φ j)) κ p - value K G Δ B κ v p| ≤ ((κ : ℝ) + 1)⁻¹ := by
    refine (eventually_all_finite hfin).mpr fun p _ => ?_
    by_cases hy : Function.Injective (Fin.cons 0 (Fin.cons (((κ : ℝ) + 1)⁻¹ • v) p.config) :
        Config 2 (p.1 + 2))
    · have hx := Stencil.tendsto_config (mesh_vanishing.comp (scale_atTop hr' κ))
        (tendsto_const_nhds (x := p.config))
      have hl := residual_limit hi hB hr' hd hv κ p.2.1 hy hx
      filter_upwards [Metric.tendsto_nhds.mp hl ((κ : ℝ) + 1)⁻¹ (by positivity)] with j hj _
      rw [Real.dist_eq] at hj
      exact hj.le
    · exact .of_forall fun _ h => (hy h).elim
  obtain ⟨j, hj, hj'⟩ := (hall.and ((reach_atTop hr').eventually_ge_atTop (κ + 1))).exists
  exact ⟨ξ (φ j), v, hj', hp _, hv, hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
