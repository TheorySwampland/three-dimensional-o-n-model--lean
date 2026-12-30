module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test

/-! The height of a mark in a signed average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample} {k : Nets.Label}
    {d L E F : ℝ}

theorem signed_height_of_mean (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hu : (∫ η, (Nets.affineChange β N) W ν r p (replaceHeight (!k.1) ω η) k
      ∂Height.law.toMeasure) ≤ leverPrice N.k * N.depth k.1 ^ 4 * d)
    (hs : Integrable (fun η => N.splitCost W ν p r (replaceHeight (!k.1) ω η) k)
      Height.law.toMeasure)
    (he : (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤ E)
    (hf : N.HeightChange W ν p r ω k F) (hL : 0 < L) :
    (∫ η, wallReading β ν (total r (N.changes W ν p k.1 (replaceHeight (!k.1) ω η))) r
      ∂Height.law.toMeasure) ≤
      E + 2 * F + (L * (leverPrice N.k * N.depth k.1 ^ 4 * d) +
        speedPrice N.k W * N.depth k.1 ^ 4 / L) := by
  obtain ⟨g, hg, hj, hq⟩ := hf
  have hi := (Nets.integrable_affineChange_height (β := β) N) W ν r p (!k.1) ω k
  let t := speedPrice N.k W * N.depth k.1 ^ 4 / L
  have ht : Integrable (fun _ => t) Height.law.toMeasure := integrable_const _
  have hm := (hs.add (hg.const_mul 2)).add ((hi.const_mul L).add ht)
  refine (integral_mono_of_nonneg (.of_forall fun _ => ?_) hm ?_).trans ?_
  · exact integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [hq] with η hη
    have h₀ : N.anchor (replaceHeight (!k.1) ω η) k = 0 := by
      rw [anchor, N.point_replaceHeight]
      exact ha
    exact (Nets.signed_wall_direct N) W hν hc p hr h₀ hη hL
  rw [integral_add' (hs.add (hg.const_mul 2)) ((hi.const_mul L).add ht),
    integral_add' hs (hg.const_mul 2), integral_add' (hi.const_mul L) ht, integral_const,
    probReal_univ, one_smul]
  simp only [integral_const_mul]
  exact add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hj zero_le_two))
    (add_le_add (mul_le_mul_of_nonneg_left hu hL.le) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
