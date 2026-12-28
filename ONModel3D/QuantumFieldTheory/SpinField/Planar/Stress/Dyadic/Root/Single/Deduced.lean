module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Root.Equal

/-! The same variation estimate treats both originally clipped grids.
For either endpoint duplicate its spacing, mark the opposite colour
at the origin, and keep the complete first colour of this auxiliary
pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {b : Bool} {ℓ₀ M L E A : ℝ} {n m : ℕ} {h : ℕ → ℝ}

theorem single_at (hb : SectorAt ν W N.k N.D ℓ₀ M E)
    (hℓ : ℓ₀ ≤ N.length b) (hL : 65536 ≤ L) (hle : L ≤ N.depth b)
    (hR : N.depth b ≤ 5 * L) (hM : M / 2 ≤ L) (hu : L ≤ 4 * M) :
    N.SingleBudget W ν b L E := by
  have h₁ : 1 ≤ L := by linarith
  refine N.singleBudget W hL hle (N.singleTV_of_sector W hL hle hR ?_)
  intro P x g
  refine hb P rfl rfl (N.equalMesh_comparable b h₁) (fun _ => hℓ) ?_
    (6 * N.reach) (Nat.mul_le_mul_left _ (N.equalMesh_reach b h₁ hle))
    _ _ (N.equalMesh_anchor b h₁ x g)
  intro t
  change M / 2 ≤ (N.equalMesh b h₁).depth t ∧ (N.equalMesh b h₁).depth t ≤ 4 * M
  rw [N.equalMesh_depth]
  exact ⟨hM,hu⟩

theorem both_at (hs : N.Scheduled h A n m) (hA : 0 ≤ A)
    (hsep : SectorAt ν W N.k N.D ℓ₀ (Mesh.depth A (h m)) E)
    (hℓ : ∀ b, ℓ₀ ≤ N.length b) (hn : 65536 ≤ Mesh.depth A (h n))
    (hr : Mesh.depth A (h m) ≤ 5/4 * Mesh.depth A (h n)) :
    N.SingleBudget W ν false (Mesh.depth A (h n)) E ∧
      N.SingleBudget W ν true (Mesh.depth A (h m)) E := by
  have he := hs.adjacent.depth_le hA
  have hm := hn.trans he
  refine ⟨N.single_at W hsep (hℓ false) hn (he.trans (hs.depth_lower hA false))
    ?_ ?_ ?_,N.single_at W hsep (hℓ true) hm (hs.depth_lower hA true) ?_ ?_ ?_⟩
  · linarith only [hr,hs.depth_upper hA false]
  · linarith only [hr,hn]
  · linarith only [he,hn]
  · linarith only [hm,hs.depth_upper hA true]
  · linarith only [hm]
  · linarith only [hm]

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
