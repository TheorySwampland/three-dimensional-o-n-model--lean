module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap

/-! The bound on the energy fluctuations on finite quotients of the lattice in a
homogeneous field, uniform-phase-diagram/arm/thermal.md, equation (1). The only
input is the lower bound for the matrix of the unit spins at an independent set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory LeeYang PhaseDiagram Response
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

omit [Fintype T] in
/-- Every site of a quotient has at most six bonds. -/
theorem torus_degree (p : Site →+ T) (i : T) (s : Finset (T × Fin 3))
    (hs : ∀ e ∈ s, e.1 = i ∨ target p e = i) : s.card ≤ 6 := by
  classical
  have h1 : s ⊆ Finset.univ.image (fun k : Fin 3 => (i, k)) ∪
      Finset.univ.image fun k : Fin 3 => (i - p (Pi.single k 1), k) := by
    intro e he
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hs e he with h | h
    · exact Or.inl ⟨e.2, Finset.mem_univ _, by rw [← h]⟩
    · refine Or.inr ⟨e.2, Finset.mem_univ _, ?_⟩
      rw [← h, target, add_sub_cancel_right]
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun k => (i, k))
  have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun k => (i - p (Pi.single k 1), k))
  rw [Finset.card_univ, Fintype.card_fin] at h3 h4
  omega

/-- The energy fluctuations on all finite quotients with one constant on a compact interval of
inverse temperatures. -/
theorem exists_torus_variance (hN : 2 ≤ (N : ℕ)) (hS : Lift.SpinBound N) {r₀ : ℝ} (hr : 0 < r₀)
    (r₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (T : Type) [AddCommGroup T] [Fintype T] (p : Site →+ T),
      ∀ β ∈ Set.Icc r₀ r₁, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ e : Fin N,
        covariance (tilt β p e h) (torusEnergy p) (torusEnergy p) ≤
          C * h ^ (-(2 / 3) : ℝ) * Fintype.card T := by
  obtain ⟨C, hC, hv⟩ := exists_bond_variance (b₁ := r₁) hN hS 6 hr
  refine ⟨3 * C, by positivity, ?_⟩
  intro T _ _ p β hβ h hh hh1 e
  have h1 := hv T (T × Fin 3) Prod.fst (target p) (fun _ => β) h (torus_degree p) (fun _ => hβ.1)
    (fun _ => hβ.2) hh hh1 e fun _ => 1
  have h2 : (fun s : T → Spin N => ∑ b : T × Fin 3,
      (1 : ℝ) * ⟪(s b.1).val, (s (target p b)).val⟫_ℝ) = torusEnergy p := by
    funext s
    simp only [one_mul]
    rw [Fintype.sum_prod_type]
    rfl
  rw [h2, ← tilt_eq_energy p β e h] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The bound on dyadic tori used for the response at nearby temperatures. -/
theorem energy_variance (hN : 2 ≤ (N : ℕ)) (hS : Lift.SpinBound N) (r₀ r₁ : ℝ) (hr : 0 < r₀) :
    Temperature.EnergyVariance N r₀ r₁ := by
  obtain ⟨C, hC, hv⟩ := exists_torus_variance hN hS hr r₁
  exact ⟨C, hC, fun β hβ h hh hh1 k e => hv (DyadicTorus k) (dyadicProjection k) β hβ h hh hh1 e⟩

/-- The same bound from the lower bound for the circle system. -/
theorem energy_variance_of_circle (hC : Lift.CircleBound) (hN : 2 ≤ (N : ℕ)) (r₀ r₁ : ℝ)
    (hr : 0 < r₀) : Temperature.EnergyVariance N r₀ r₁ :=
  energy_variance hN (Lift.spin_bound hC N) r₀ r₁ hr


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
