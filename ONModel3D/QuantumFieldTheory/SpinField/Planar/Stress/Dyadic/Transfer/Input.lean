module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.SplitTV
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation

/-! A single spin-window estimate supplies all annular inputs on the
two-color plan. The slab next to the wall is tested under the true
field law, before the probability comparison with the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ} {d E : ℝ}

theorem inputAt_of_pair (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (hM : ∀ b, 65536 ≤ N.depth b)
    (hE : 0 ≤ E) (hd : 2 * E ≤ d)
    (hp : ∀ ω k, N.anchor ω k = 0 → N.CentralPair W ν r L ω k)
    (hs : ∀ ω k, N.anchor ω k = 0 → N.SectorTV W ν r ω k E) :
    N.InputAt W ν r L d E := by
  have h₀ : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
  have h₁ : 0 < N.reach := (Nat.cast_pos (α := ℝ)).mp (by linarith [N.width_four])
  have hr' : 1 ≤ r := by omega
  have hd' : 0 ≤ d := (mul_nonneg zero_le_two hE).trans hd
  exact ⟨hp, fun ω k ha => (hs ω k ha).meanLong hM,
    fun p ω k ha => N.splitCost_mean_tv W hν hc p (hs ω k ha).split,
    fun p ω k ha => N.affineChange_height_tv W ν r p hν hr' hc (!k.1) ω k hd'
      ((hs ω k ha).spin hr ha hE hd)⟩

theorem inputAt_of_survey (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (hM : ∀ b, 65536 ≤ N.depth b)
    (hE : 0 ≤ E) (hd : 2 * E ≤ d)
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (hp : ∀ ω k, N.anchor ω k = 0 → ∀ S, S ⊆ N.enlarged ω k → ∀ j : ↥S,
      (Fintype.card (↥S × Fin 2) : ℝ) ≤ (L : ℝ) →
      Chain.Central (N.surveyAcceleration W ν r ω k S j) ν L)
    (hs : ∀ ω k, N.anchor ω k = 0 → N.SectorTV W ν r ω k E) :
    N.InputAt W ν r L d E := by
  refine N.inputAt_of_pair W hν hc hr hM hE hd ?_ hs
  intro ω k ha
  have hi : N.enlarged ω k ⊆ N.enlarged ω k := Finset.Subset.refl _
  have hj : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  exact ⟨hp ω k ha _ hi _ (N.patch_card_le hc hi (hcount k.1)),
    hp ω k ha _ hj _ (N.patch_card_le hc hj (hcount k.1))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
