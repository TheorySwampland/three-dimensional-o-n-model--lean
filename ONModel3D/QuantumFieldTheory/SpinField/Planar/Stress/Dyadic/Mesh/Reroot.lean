module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import Mathlib.Tactic.Linarith

/-!
# The mirror of an increment

The undifferentiated part and the error of changing the cutoff are
both evaluated on the initial free wall. The first and second spatial
terms use the half-distance mirror.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open NonGaussian Displacement Shell

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r k s : ℕ}
    {X E : Observable} {W : Site → Observable} {H B ε J : ℝ}

theorem Rerooted.mirror (h : Rerooted ν r X E W B)
    (hd : MomentDecay ν r W k ε H) (hH : 0 ≤ H) (hε : 0 < ε)
    (hν : IsFreeBoundaryState betaChi ν) (hJ : 0 < J)
    (hb : ∀ r : ℕ, 0 < r → ∀ Y : Observable, Measurable Y → MemLp Y 2 ν.toMeasure →
      DependsOn Y (box r : Set Site) → ∀ s : ℕ, 8 * r < s →
        Shell.mirror ν Y s ≤ J * prediction Y r)
    (hr : 0 < r) (hs : 8 * r < s) (hk : k * r ≤ s / 2) :
    Shell.mirror ν X s ≤ J * B + shiftCost Displacement.cost ε * H * ((r : ℝ) / s) ^ (3 + ε) := by
  have ht : InBox ν r (Root.total r W) := Displacement.total_support h.readings
  have h₁ := hb r hr E h.error.measurable h.error.memLp h.error.dependsOn s hs
  have h₂ := hb r hr _ ht.measurable ht.memLp ht.dependsOn s hs
  have hsum : InBox ν s (Root.shiftSum r W) := by
    apply InBox.sum
    intro u hu
    exact ((h.readings u hu).move hν hu).enlarge (by omega)
  have he : InBox ν s E := h.error.enlarge (by omega)
  rw [h.eq]
  refine (Displacement.add_le hν he hsum).trans ?_
  have h₃ := shiftSum_le hν h.readings hr hs.le
  have h₄ := hd.shift hH hε cost_pos (by omega : 2 ≤ s) hk hr
  linarith only [h₁, h₂, h₃, h₄, mul_le_mul_of_nonneg_left h.cost hJ.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
