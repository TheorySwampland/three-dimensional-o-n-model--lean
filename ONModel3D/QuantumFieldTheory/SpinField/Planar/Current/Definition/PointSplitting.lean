module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current

/-! S19 (2)–(3) and S21 (4). Each pair has its own axis and half-width.
Order the two spins from the negative to the positive endpoint so that
the determinant has the sign of the positive lattice bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open Critical.Interaction hiding radius
open Critical QFTInfra.Foundation

/-- Replace all current insertions simultaneously by magnetic pairs.
The first m positions are their centers. The remaining n are spin positions.
The sum expands one determinant per pair. -/
def spinPairKernel (K : Kernel 2) (Δ B : ℝ) {m n : ℕ}
    (v : Fin m → Point 2) (h : Fin m → Spacing) (l : Fin n → Fin 2)
    (x : Config 2 (m + n)) : ℝ :=
  let p := fun i => x (Fin.castAdd n i)
  let w := fun i => (h i).val • v i
  let pts := Fin.append (fun i => p i - w i)
    (Fin.append (fun i => p i + w i) (fun i => x (Fin.natAdd m i)))
  (∏ i, (2 * (h i).val) ^ (2 * Δ - 2) / (8 * Real.pi * B)) *
    ∑ s : Fin m → Bool,
      let first : Fin m → Fin 2 := fun i => if s i then 0 else 1
      let second : Fin m → Fin 2 := fun i => if s i then 1 else 0
      (∏ i, orientation (first i) (second i)) *
        K (m + (m + n)) (Fin.append first (Fin.append second l)) pts

/-- The corresponding product of polarized conserved currents and spins. -/
def polarizedKernel (G : Mixed) {m n : ℕ} (v : Fin m → Point 2) (l : Fin n → Fin 2) :
    Config 2 (m + n) → ℝ :=
  G (m + n) (Fin.append (fun i => .inr ((), v i)) (spin ∘ l))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
