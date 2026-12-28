module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Instance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Family

/-! Choosing the block multiplier after the shell count fixes the
height loss before the small information budget is chosen. Only the
final lower bound on the physical block size depends on both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal
open Filter

namespace Band

variable {ν : Grid.Law} {M ξ m : ℝ} {δ : ℕ → ℝ}

theorem cost_le {C : ℝ} (R n : ℕ) (hξ : 0 < ξ) (hm : 0 < m)
    (h : (price R ^ (n+n)).toReal * 6 * C / ξ^2 ≤ m) :
    price R ^ (n+n) * (6 * ENNReal.ofReal (C/m)) ≤ ENNReal.ofReal (ξ^2) := by
  have hp : price R ^ (n+n) ≠ ⊤ := by
    have := price_ne_top R
    finiteness
  have he : (price R ^ (n+n)).toReal * (6 * (C/m)) ≤ ξ^2 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, div_le_iff₀ hm, mul_comm (ξ^2)]
    exact (div_le_iff₀ (sq_pos_of_pos hξ)).mp h
  have he' := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)] at he'
  simpa using he'

theorem width_tendsto (hm : 0 < m) :
    Tendsto (fun ℓ : ℝ => width ⌊m * ℓ⌋₊) atTop atTop := by
  have ht : Tendsto (fun ℓ : ℝ => ⌊m * ℓ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hm)
  exact tendsto_atTop_mono (fun ℓ => by change ⌊m*ℓ⌋₊ ≤ 2 * ⌊m*ℓ⌋₊ + 1; omega) ht

theorem parameters (hA : Scaling.Equator.Window.Ramp.Shell.Average ν)
    (hM : 1 ≤ M) (hδ : ∀ n, 0 < δ n)
    (R : ℕ → ℕ) (D : ℕ → ℝ) (hξ : 0 < ξ) :
    ∃ (n : ℕ) (m ε : ℝ), 100 ≤ m ∧ D n ≤ m ∧ 0 < ε ∧
      price (R n) ^ (n+n) * (6 * ENNReal.ofReal ε) ≤ ENNReal.ofReal (ξ^2) ∧
      ∀ᶠ ℓ : ℝ in atTop,
        Offered ν n M (δ n) m (width ⌊m*ℓ⌋₊) (ENNReal.ofReal ε) := by
  obtain ⟨n,_,he⟩ := hA
  obtain ⟨C,hC,hf⟩ := he M hM (δ n) (hδ n)
  let P := (price (R n) ^ (n+n)).toReal * 6 * C / ξ^2
  obtain ⟨m,hm,hD,hP,hB⟩ := ((eventually_ge_atTop (100:ℝ)).and
    ((eventually_ge_atTop (D n)).and ((eventually_ge_atTop P).and hf))).exists
  have hu : 0 < m := by linarith
  refine ⟨n,m,C/m,hm,hD,div_pos hC hu,cost_le _ _ hξ hu hP,?_⟩
  exact (width_tendsto hu).eventually hB

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
