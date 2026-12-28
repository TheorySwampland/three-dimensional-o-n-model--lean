module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum

/-!
# The lowest magnetic contribution of a three-spin cluster

Two internal colors are contracted at the two displaced points. The
coefficient is independent of the number, colors and positions of the
separated spectator fields.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion

open Critical Critical.Interaction Scaling Filter QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open scoped Topology


/-- Fusion into a single magnetic component at the cluster center. -/
def Magnetic (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ (i : Fin 2) (u v : Point 2), u ≠ 0 → v ≠ 0 → u ≠ v →
    ∃ c : ℝ, ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n),
      Function.Injective (Fin.cons 0 y) →
      Tendsto (fun s : ℝ => s ^ (2 * Δ) * ∑ a : Fin 2,
        K (n + 3) (Fin.cons a (Fin.cons a (Fin.cons i l)))
          (Fin.cons (s • u) (Fin.cons (s • v) (Fin.cons 0 y)))) (𝓝[>] 0)
        (𝓝 (c * K (n + 1) (Fin.cons i l) (Fin.cons 0 y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion
end
