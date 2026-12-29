module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Schedule

/-! Preserve a growing finite set of dipole steps and angular
estimates on each mesh. The angular constant is chosen separately for
each tolerance before this diagonalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction Filter
open scoped Topology

open Mode (radius)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ} {e a : ℝ}

theorem retain (h : ∀ j : ℕ, ∀ δ > (0:ℝ), ∃ N : ℝ, ∀ᶠ i in atTop, ∀ᶠ n in atTop,
    Bound (L n) G H A (r i) (radius j (S i)) (z i) e a N δ) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ n in atTop, good i n) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Control (L ∘ v) G H A r S z e a := by
  let ε (m : ℕ) := 1 / ((m:ℝ) + 1)
  choose N hN using fun j m => h j _ (by unfold ε; positivity : 0 < ε m)
  let F (j m _dummy i n : ℕ) :=
    Bound (L n) G H A (r i) (radius j (S i)) (z i) e a (N j m) (ε m)
  obtain ⟨good,hg,ht⟩ := Mode.grid F
  refine ⟨good,hg,fun v hv j δ hδ => ?_⟩
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,hm⟩ := (he.eventually_le_const hδ).exists
  refine ⟨N j m,?_⟩
  filter_upwards [ht v hv j m 0 (hN j m)] with i hi
  exact ⟨hi.step.trans (mul_le_mul_of_nonneg_right hm (by positivity)),
    hi.outer.trans (add_le_add le_rfl hm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
