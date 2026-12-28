module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance

/-! Integrate one complete height layer at fixed positions and order.
A single affine term controls all displacement labels. The local
comparison and the signed chain change use separate integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample} {k : Label}
    {d L E F : ℝ}

def leverPrice (k : ℕ) := 9 * (capacity k * 5 ^ 3) * 500

theorem leverPrice_pos (k : ℕ) : 0 < leverPrice k := by
  have := capacity_pos k
  unfold leverPrice
  positivity

/-- Only the heights of the complete side need to be averaged. -/
def HeightChange (ν : Grid.Law) (p : Part) (r : ℕ) (ω : Sample) (k : Label) (F : ℝ) : Prop :=
  ∃ g : Height.Label → ℝ, Integrable g Height.law.toMeasure ∧
    (∫ η, g η ∂Height.law.toMeasure) ≤ F ∧
    ∀ᵐ η ∂Height.law.toMeasure,
      let z := replaceHeight (!k.1) ω η
      Chain.ChangeBound (N.largeTable W ν r z k) (N.patchTable W ν r z k)
        (N.oldEntry z k) ν (N.depth k.1) p (g η)

theorem signed_height_of_mean (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hu : (∫ η, N.affineChange W ν r p (replaceHeight (!k.1) ω η) k
      ∂Height.law.toMeasure) ≤ leverPrice N.k * N.depth k.1 ^ 4 * d)
    (hs : Integrable (fun η => N.splitCost W ν p r (replaceHeight (!k.1) ω η) k)
      Height.law.toMeasure)
    (he : (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤ E)
    (hf : N.HeightChange W ν p r ω k F) (hL : 0 < L) :
    (∫ η, wallReading ν (total r (N.changes W ν p k.1 (replaceHeight (!k.1) ω η))) r
      ∂Height.law.toMeasure) ≤
      E + 2 * F + (L * (leverPrice N.k * N.depth k.1 ^ 4 * d) +
        speedPrice N.k W * N.depth k.1 ^ 4 / L) := by
  obtain ⟨g, hg, hj, hq⟩ := hf
  have hi := N.integrable_affineChange_height W ν r p (!k.1) ω k
  let t := speedPrice N.k W * N.depth k.1 ^ 4 / L
  have ht : Integrable (fun _ => t) Height.law.toMeasure := integrable_const _
  have hm := (hs.add (hg.const_mul 2)).add ((hi.const_mul L).add ht)
  refine (integral_mono_of_nonneg (.of_forall fun _ => ?_) hm ?_).trans ?_
  · exact integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [hq] with η hη
    have h₀ : N.anchor (replaceHeight (!k.1) ω η) k = 0 := by
      rw [anchor, N.point_replaceHeight]
      exact ha
    exact N.signed_wall_direct W hν hc p hr h₀ hη hL
  rw [integral_add' (hs.add (hg.const_mul 2)) ((hi.const_mul L).add ht),
    integral_add' hs (hg.const_mul 2), integral_add' (hi.const_mul L) ht, integral_const,
    probReal_univ, one_smul]
  simp only [integral_const_mul]
  exact add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hj zero_le_two))
    (add_le_add (mul_le_mul_of_nonneg_left hu hL.le) le_rfl)

theorem signed_height (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hd : 0 ≤ d) (hb : N.HeightBudget W ν r (!k.1) ω k d)
    (hs : Integrable (fun η => N.splitCost W ν p r (replaceHeight (!k.1) ω η) k)
      Height.law.toMeasure)
    (he : (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤ E)
    (hf : N.HeightChange W ν p r ω k F) (hL : 0 < L) :
    (∫ η, wallReading ν (total r (N.changes W ν p k.1 (replaceHeight (!k.1) ω η))) r
      ∂Height.law.toMeasure) ≤
      E + 2 * F + (L * (leverPrice N.k * N.depth k.1 ^ 4 * d) +
        speedPrice N.k W * N.depth k.1 ^ 4 / L) :=
  N.signed_height_of_mean W hν hc p hr ha
    (N.affineChange_height W ν r p hc (!k.1) ω k hd hb) hs he hf hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
