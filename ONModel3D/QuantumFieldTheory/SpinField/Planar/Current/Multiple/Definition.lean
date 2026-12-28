module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition

/-!
# Splitting currents into magnetic pairs

The first predicate replaces all currents at once. Widths are
independent, directions may vary, and position derivatives are included.
The second replaces one current and keeps every other insertion, which
can be a current or a spin with any polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical.Interaction hiding radius
open Critical Filter QFTInfra.Foundation
open scoped Topology

/-- Every current is the limit of its own magnetic pair, uniformly on
compact sets of distinct points and in the order of the derivatives. -/
def HasPointSplitting (K : Kernel 2) (Δ B : ℝ) (G : Mixed) : Prop :=
  ∀ m n (l : Fin n → Fin 2) (I : List (Fin (m + n) × Fin 3)) (A : Set (Config 2 (m + n))),
    IsCompact A → (∀ x ∈ A, Function.Injective x) →
    ∀ v : ℕ → Fin m → Point 2, (∀ k j, radius (v k j) = 1) →
    ∀ h : ℕ → Fin m → Spacing, (∀ j, Tendsto (fun k => h k j) atTop atBot) →
    TendstoUniformlyOn (fun k x =>
      partialDerivatives I (spinPairKernel K Δ B (v k) (h k) l) x -
      partialDerivatives I (polarizedKernel G (v k) l) x) (fun _ => 0) atTop A

/-- One determinant at half-width h against the remaining insertions.
The first spin is at the negative end of the axis. -/
def splitPair (G : Mixed) (Δ B h : ℝ) (v p : Point 2) {n : ℕ}
    (l : Fin n → Label) (y : Config 2 n) : ℝ :=
  let u := h • v
  (2 * h) ^ (2 * Δ - 2) / (8 * Real.pi * B) *
    (G (n + 2) (Fin.cons (spin 0) (Fin.cons (spin 1) l)) (Fin.cons (p - u) (Fin.cons (p + u) y)) -
      G (n + 2) (Fin.cons (spin 1) (Fin.cons (spin 0) l)) (Fin.cons (p - u) (Fin.cons (p + u) y)))

/-- A single current can be split in the presence of any other insertions. -/
def HasSingleSplitting (G : Mixed) (Δ B : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Label) (y : Config 2 n) (p : Point 2),
    Function.Injective (Fin.cons p y) → ∀ v : Point 2, radius v = 1 →
      Tendsto (fun h => splitPair G Δ B h v p l y) (𝓝[>] 0)
        (𝓝 (G (n + 1) (Fin.cons (.inr ((), v)) l) (Fin.cons p y)))

/-- The splitting of one current is uniform on compact sets of all positions,
including the positions of the remaining currents. -/
def HasUniformSplitting (G : Mixed) (Δ B : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Label) (v : Point 2), radius v = 1 →
    ∀ A : Set (Point 2 × Config 2 n), IsCompact A →
      (∀ w ∈ A, Function.Injective (Fin.cons w.1 w.2)) →
      TendstoUniformlyOn (fun h (w : Point 2 × Config 2 n) => splitPair G Δ B h v w.1 l w.2)
        (fun w => G (n + 1) (Fin.cons (.inr ((), v)) l) (Fin.cons w.1 w.2)) (𝓝[>] 0) A

theorem HasUniformSplitting.single {G : Mixed} {Δ B : ℝ} (h : HasUniformSplitting G Δ B) :
    HasSingleSplitting G Δ B := by
  intro n l y p hi v hv
  have hs : ∀ w ∈ ({(p, y)} : Set (Point 2 × Config 2 n)),
      Function.Injective (Fin.cons w.1 w.2) := by
    rintro w rfl
    exact hi
  exact (h n l v hv _ isCompact_singleton hs).tendsto_at (Set.mem_singleton _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
