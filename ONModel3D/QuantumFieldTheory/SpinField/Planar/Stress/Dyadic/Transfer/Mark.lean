module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Refresh

/-! The integrated exchange for one marked point.
Only its location stays fixed. The sizes of the errors in both
tables and of the local comparison may vary with the height sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {L : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- Local comparison with the two rerooted full sums, both centered
under the true field law. -/
def localError (ν : Grid.Law) (r : ℕ) (p : Part) (ω : Sample) (k : Label) : ℝ :=
  ∫ σ, |total r (N.changes W ν p k.1 ω) σ -
    (Grid.centered ν (Chain.fullRead (N.largeTable W ν r ω k) ν (N.depth k.1) p) σ -
     Grid.centered ν (Chain.fullRead (N.patchTable W ν r ω k) ν (N.depth k.1) p) σ)|
      ∂ν.toMeasure

theorem mark_average (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (p : Part) (k : Label) (u : Ω → Sample)
    {f g h v : Ω → ℝ} (hi : Integrable f ρ) (hj : Integrable g ρ)
    (ht : Integrable h ρ) (hv : Integrable v ρ) (hL : 0 < L)
    (he : ∀ᵐ η ∂ρ, Chain.Residual (N.largeTable W ν r (u η) k) ν (N.depth k.1) p (f η))
    (hf : ∀ᵐ η ∂ρ, Chain.Residual (N.patchTable W ν r (u η) k) ν (N.depth k.1) p (g η))
    (hx : ∀ᵐ η ∂ρ, N.localError W ν r p (u η) k ≤ h η)
    (hd : ∀ᵐ η ∂ρ, N.affineChange W ν r p (u η) k ≤ v η) :
    (∫ η, wallReading ν (total r (N.changes W ν p k.1 (u η))) r ∂ρ) ≤
      (∫ η, h η ∂ρ) + (2 * (∫ η, f η ∂ρ) + 2 * (∫ η, g η ∂ρ)) +
        (L * (∫ η, v η ∂ρ) + speedPrice N.k W * N.depth k.1 ^ 4 / L) := by
  let C := speedPrice N.k W * N.depth k.1 ^ 4 / L
  have hp := hi.const_mul 2
  have hq := hj.const_mul 2
  have hs := hv.const_mul L
  have hc' : Integrable (fun _ : Ω => C) ρ := integrable_const _
  have hm := (ht.add (hp.add hq)).add (hs.add hc')
  refine (integral_mono_of_nonneg (.of_forall fun η => ?_) hm ?_).trans_eq ?_
  · exact integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [he, hf, hx, hd] with η h₁ h₂ h₃ h₄
    refine (N.wall_exchange W hν hc hr p (u η) k (R := h η) h₃ h₁ h₂ hL).trans ?_
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h₄ hL.le) le_rfl)
  rw [integral_add' (ht.add (hp.add hq)) (hs.add hc'), integral_add' ht (hp.add hq),
    integral_add' hp hq, integral_add' hs hc', integral_const, probReal_univ, one_smul]
  simp only [integral_const_mul, C]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
