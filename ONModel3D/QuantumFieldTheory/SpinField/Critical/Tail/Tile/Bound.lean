module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile.Normalization

/-! Pass from a bound for ordered layer integrals to the joint
Gibbs observation on an actual dyadic cube, continuity/tail.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Layer
open scoped ENNReal Topology InnerProductSpace

variable {N : ℕ+}

variable {k Q d : ℕ} {β : ℝ}

def perturbation (k d : ℕ) (W : Patch N Q → Patch N Q → ℝ) (p : Pair N) :=
  ∏ z, ∏ j, W (Layer.read Q (origin k Q d z j) p)
    (Layer.read Q (origin k Q d z j + step) p)

theorem continuous_perturbation (k d : ℕ) {W : Patch N Q → Patch N Q → ℝ}
    (hc : Continuous (Function.uncurry W)) : Continuous (perturbation k d W) :=
  continuous_finsetProd _ fun z _ => continuous_finsetProd _ fun j _ =>
    hc.comp ((continuous_read N Q (origin k Q d z j)).prodMk
      (continuous_read N Q (origin k Q d z j + step)))

theorem perturbed_weight (h : 2^(k+2) = d*Q) (β : ℝ)
    (W : Patch N Q → Patch N Q → ℝ) (p : Copies N k) :
    perturbation k d W (extend p) * doubleWeight β p =
      cyclic (layerWeight β) (blockLink (blocks h) (fun x y => Layer.cross β x y * W x y))
        (stack N k p) := by
  rw [doubleWeight_eq h,perturbation,cyclic,cyclic,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro z _
  simp only [read_stack h,read_stack_next h,blockLink,Finset.prod_mul_distrib]
  ring

theorem integral_blocks_eq (h : 2^(k+2) = d*Q) (β : ℝ)
    (W : Patch N Q → Patch N Q → ℝ) (hc : Continuous (Function.uncurry W)) :
    (∫ p, perturbation k d W p ∂periodic N β k) =
      periodicIntegral (prior N k) (2^(k+2)) (layerWeight β) (blocks h)
        (fun x y => Layer.cross β x y * W x y) /
      periodicIntegral (prior N k) (2^(k+2)) (layerWeight β) (blocks h) (Layer.cross β) := by
  rw [periodic_integral β k (continuous_perturbation k d hc),periodicIntegral_denominator,
    periodicIntegral,← (stack_preserving N k).integral_comp']
  simp only [perturbed_weight h]

theorem integral_blocks_le (h : 2^(k+2) = d*Q) (W : Patch N Q → Patch N Q → ℝ)
    (hc : Continuous (Function.uncurry W)) (c : ℝ) (hbound : BlockBound k d β W c) :
    (∫ p, ∏ z, ∏ j, W (Layer.read Q (origin k Q d z j) p)
      (Layer.read Q (origin k Q d z j + step) p) ∂periodic N β k) ≤ c := by
  change (∫ p, perturbation k d W p ∂periodic N β k) ≤ c
  rw [integral_blocks_eq h β W hc,div_le_iff₀ (denominator_pos h N β)]
  exact hbound (prior N k) (layerWeight β) (blocks h)
    (continuous_layerWeight N k β) (fun x => (layerWeight_pos β x).le) (continuous_blocks N h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile
end
