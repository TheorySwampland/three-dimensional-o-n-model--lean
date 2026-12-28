module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! Passing the quadratic coefficient through the near-pair singularities.
A slightly larger exponent may be used on the lattice. The limiting
integrand is then estimated with the exponent of the actual cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Diagonal

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY QFTInfra.Foundation
open NonGaussian.Bridge.Arm (readCharge)
open scoped Topology

variable {J : Type} [Fintype J] {K : J → Set (Point 2 × Point 2)}

theorem ae_gap (K : J → Set (Point 2 × Point 2)) :
    ∀ᵐ z ∂domain K, ∀ i, 0 < gap z i := by
  refine ae_all_iff.mpr fun i => ?_
  have ht := (Measure.quasiMeasurePreserving_eval (fun j => volume.restrict (K j)) i).ae
    (ae_restrict_of_ae Collision.ae_ne)
  filter_upwards [ht] with z hz using norm_pos_iff.mpr (sub_ne_zero.mpr hz)

/-- The lattice diagonal can be ignored after domination in unit window
coordinates. A fixed strict margin below `3/4` is sufficient. -/
theorem convergence (hk : ∀ i, IsCompact (K i)) {Δ' R : ℝ}
    (hΔ : 0 < Δ') (h₃ : Δ' < 3/4) (hR : 0 ≤ R)
    {g : ℕ → Positions J → ℝ} {f : Positions J → ℝ}
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (domain K))
    (hb : ∀ᶠ n in atTop, ∀ᵐ z ∂domain K, |g n z| ≤ R * cost (4*Δ') z)
    (ht : ∀ z, (∀ i, 0 < gap z i) → Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => ∫ z, g n z ∂domain K) atTop (𝓝 (∫ z, f z ∂domain K)) := by
  obtain ⟨q, hq, hq'⟩ := exists_between (show 4*Δ' < 3 by linarith)
  have hp : 0 < 4*Δ' := by positivity
  have hi := integrable hk (hp.trans hq) hq'
  refine tendsto_integral_filter_of_dominated_convergence (fun z => R * envelope q z)
    hm ?_ (hi.const_mul _) ((ae_gap K).mono ht)
  filter_upwards [hb] with n hn
  filter_upwards [hn] with z hz
  rw [Real.norm_eq_abs]
  exact hz.trans (mul_le_mul_of_nonneg_left (le_envelope hp hq z) hR)

/-- A signed test on each actual row yields the nonnegative polynomial
and its cost. The two-copy bound only requires the improved pointwise
estimate above the separation cutoff. -/
theorem quadratic {I : ℕ → Type} [∀ n, Fintype (I n)]
    {β τ b : ℕ → ℝ} {p r : ℕ → Charge Site}
    {s : ∀ n, I n → Charge Site} {c : ∀ n, I n → ℝ}
    {y L w Δ Δ' R q D M S C : ℝ}
    (hk : ∀ i, IsCompact (K i)) (hΔ' : 0 < Δ') (h₃' : Δ' < 3/4) (hR : 0 ≤ R)
    (hΔ : 0 < Δ) (hq : 4*Δ < q) (h₃ : q < 3) (hd : M + 11 ≤ D * (q - 4*Δ))
    (hS : 1 ≤ S) (hC : 0 ≤ C)
    (hβ : ∀ᶠ n in atTop, 0 ≤ β n) (hτ : ∀ᶠ n in atTop, 0 ≤ τ n)
    (hy : Tendsto (fun n => let v := readCharge (freeState (β n))
      τ n * (mark v (p n) (r n) / v (p n))) atTop (𝓝 y))
    (hl : Tendsto (fun n => τ n * Angle.linear (readCharge (freeState (β n)))
      (p n) (r n) (b n) (s n) (c n)) atTop (𝓝 L))
    {g : ℕ → Positions J → ℝ} {f : Positions J → ℝ}
    (he : ∀ᶠ n in atTop, (∫ z, g n z ∂domain K) =
      τ n * Angle.square (readCharge (freeState (β n))) (p n) (r n) (b n) (s n) (c n))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (domain K))
    (hb : ∀ᶠ n in atTop, ∀ᵐ z ∂domain K, |g n z| ≤ R * cost (4*Δ') z)
    (ht : ∀ z, (∀ i, 0 < gap z i) → Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    (hf : Far K Δ D S w C f) (hn : Near K Δ M D S C f) :
    Quadratic y w L (∫ z, f z ∂domain K) (C * ∫ z, envelope q z ∂domain K)
      (S ^ (-(11 : ℝ))) :=
  Angle.limit hβ hτ hy hl ((convergence hk hΔ' h₃' hR hm hb ht).congr' he)
    ((le_abs_self _).trans (integral_bound hk hΔ hq h₃ hd hS hC hf hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Diagonal
