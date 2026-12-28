module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.Tactic.Linarith

/-! Apply the conditional contractions at both ends of a common coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension

open MeasureTheory Filter
open scoped Topology

variable {Ξ Ω Λ : Type*} [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {ρ : Measure Ξ} {ν : Measure Ω} {μ : Measure Λ} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
  {s : Ξ → Ω} {t : Ξ → Λ} {X Y : Λ → ℝ} {Z V : Ω → ℝ}

/-- `V` and `Y` are the paired cylinder approximations on the two spaces.
Only the target-space approximation needs a density theorem. -/
theorem compare (hs : MeasurePreserving s ρ ν) (ht : MeasurePreserving t ρ μ)
    (m : MeasurableSpace Ω) (M : MeasurableSpace Λ)
    (hZ : MemLp Z 2 ν) (hV : MemLp V 2 ν) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {ε : ℝ}
    (hz : (∫ ξ, (Z (s ξ) - X (t ξ)) ^ 2 ∂ρ) < ε)
    (hx : (∫ ω, (X ω - Y ω) ^ 2 ∂μ) < ε)
    (hv : (∫ ξ, (V (s ξ) - Y (t ξ)) ^ 2 ∂ρ) < ε)
    (hp : (∫ ξ, ((ν[V | m]) (s ξ) - (μ[Y | M]) (t ξ)) ^ 2 ∂ρ) < ε) :
    (∫ ξ, ((ν[Z | m]) (s ξ) - (μ[X | M]) (t ξ)) ^ 2 ∂ρ) < 33 * ε := by
  let _ : MeasurableSpace Ω := mΩ
  let _ : MeasurableSpace Λ := mΛ
  have hu := Coupling.chain (hZ.comp_measurePreserving hs) (hX.comp_measurePreserving ht)
    (hY.comp_measurePreserving ht) (hV.comp_measurePreserving hs)
  simp only [Function.comp_apply] at hu
  have hs' := (transfer hs m hZ hV).trans hu
  have ht' := (transfer ht M hY hX).trans_eq (transport ht hY hX)
  rw [transport ht hX hY] at hs'
  simp_rw [sub_sq_comm (Y _)] at hs' ht'
  have h := Coupling.chain
    ((hZ.condExp (m := m) one_le_two).comp_measurePreserving hs)
    ((hV.condExp (m := m) one_le_two).comp_measurePreserving hs)
    ((hY.condExp (m := M) one_le_two).comp_measurePreserving ht)
    ((hX.condExp (m := M) one_le_two).comp_measurePreserving ht)
  simp only [Function.comp_apply] at h
  linarith only [h, hs', ht', hz, hx, hv, hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension
end
