module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head

/-! A local Ward action on any finite set of isolated magnetic slots,
with a possibly different constant cutoff on each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

def localAction {n : ℕ} (Δ : ℝ) (S : Config 2 n → ℝ) (y : Config 2 n)
    (V : Point 2 → Point 2) (i : Fin n) : ℝ :=
  fderiv ℝ S y (Pi.single i (V (y i))) + Δ/3 * (∑ b, jac V (y i) b b) * S y

def LocalLaw (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n} {V : Point 2 → Point 2}
    {g : Point 2 → ℝ} {c : Fin n → ℝ}, Function.Injective y →
    ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ i, g =ᶠ[𝓝 (y i)] (fun _ => c i)) →
      localCharge G l y V g = ∑ i, c i * localAction Δ (K n l) y V i

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
