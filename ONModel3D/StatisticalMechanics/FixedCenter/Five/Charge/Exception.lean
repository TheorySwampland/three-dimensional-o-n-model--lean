module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Remainder
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Truncation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Regular

/-! The weighted budget of the original endpoint charges also controls
the density error at the exceptional coordinates, centerstep/heat.md (2).
The heat cutoff only enters through its ℓ-th power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open MeasureTheory Set
open Split (Box law plus minus)
open Transport (IsOptimal cost)
open Heat (truncated)
open Five.Differential (debit)
open Slope (ceiling)

def exceptionFactor (D : ℝ) :=
  max (4 * ceiling D ^ 2) (ceiling D ^ 2 * (multiplier D + 1))

theorem exceptionFactor_pos (D : ℝ) : 0 < exceptionFactor D :=
  lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos
    (one_pos.trans_le (Slope.one_le_ceiling D)) 2)) (le_max_left _ _)

theorem Frame.exception {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
    {π : Measure ((V → ℝ) × (V → ℝ))} {h k : ℝ}
    (hh : 0 < h) (hk : 1 ≤ k) (hs : h ^ G.ℓ ≤ k ^ (1-G.ℓ))
    (hπ : IsOptimal G.μ G.ν (cost (truncated h)) π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (hi : Integrable (debit (truncated h) π) π) :
    (∫ z, ∑ i, if h ≤ z.1 i - z.2 i ∨ 2 * z.2 i < z.1 i then (1 : ℝ) else 0 ∂π) ≤
      8 / h ^ 2 * (∫ z, cost (truncated h) z ∂π) +
      exceptionFactor G.D * (∫ z, debit (truncated h) π z ∂π) +
      exceptionFactor G.D * poly G.K * budget G.u G.v G.J G.t G.d G.ℓ G.r k G.K := by
  have := G.left.prob G.box
  have := G.right.prob G.box
  have hc := Heat.regular_truncated hh
  have hq := G.right.hasDensity G.box
  have hr := Transport.regular (G.left.hasDensity G.box) hq hc.toSmooth hc.curvature hc.bound hπ
  have h0 : 0 ≤ ∫ z, debit (truncated h) π z ∂π := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [Differential.ae_charge_nonneg hc.toSmooth hr] with z hz
    exact Finset.sum_nonneg fun i _ => hz i
  have he := Differential.exception_le G.box G.left hq hπ.toIsPlan ho hr hc hh
    (Heat.truncated_flat hh) hi (sq_nonneg (ceiling G.D)) (L := G.L) (H := G.H)
    G.level_nonneg G.high_nonneg G.level_integrable G.high_integrable G.density_bound
  refine he.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)) ?_)
  refine (mul_le_mul_of_nonneg_left (G.remainder hπ.toIsPlan ho hh hs) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (poly_pos _).le) (G.budget_nonneg hk)

/-- Bound the expected number of coordinates failing the displacement or
ratio cutoff on the ordered optimal plan. -/
theorem exception (D ℓ : ℝ) (hl : 1 < ℓ) (hu : ℓ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {u v : E → V} {J : E → ℝ}, Network u v J D → ∀ (t : E → ℝ) {d : V → ℝ}, Box d →
      ∀ {r h k : ℝ} {K : ℕ}, 0 < r → r ≤ 1 → 0 < h → h ≤ 1 → 1 ≤ k → D^2/2 ≤ K →
      h^ℓ ≤ k^(1-ℓ) →
      ∀ {π}, IsOptimal (law d (plus u v J t d)) (law d (minus u v J t d))
        (cost (truncated h)) π →
      (∀ᵐ z ∂π, z.2 ≤ z.1) → Integrable (debit (truncated h) π) π →
      (∫ z, ∑ i, if h ≤ z.1 i - z.2 i ∨ 2 * z.2 i < z.1 i then (1:ℝ) else 0 ∂π) ≤
        8 / h^2 * (∫ z, cost (truncated h) z ∂π) +
        C * (∫ z, debit (truncated h) π z ∂π) +
        C * (1+(K:ℝ))^6 * budget u v J t d ℓ r k K := by
  obtain ⟨C,hC⟩ := exists_bound D ℓ
  refine ⟨exceptionFactor D,exceptionFactor_pos D,?_⟩
  intro V E _ _ _ u v J hJ t d hd r h k K hr hr' hh _ hk hK hs π hπ ho hi
  let G : Frame V E := ⟨u,v,J,t,d,D,C,ℓ,r,K,hJ,hd,hC,hl,hu,hr,hr',hK⟩
  exact G.exception hh hk hs hπ ho hi

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
