module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Entry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer only the finite entry test from the center. No contraction away from the center is used here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Letter.Packet.Sensor (Approaches step)

theorem basin (hw : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (hn : Near μ U δ W) : Basin μ Δ K U δ := by
  let ε := (δ-cost μ W U)/4
  have h₀ : cost μ W U < δ := hn
  have hε : 0 < ε := div_pos (sub_pos.mpr h₀) (by norm_num)
  have h₁ : Near μ U (δ-3*ε) W := by
    change cost μ W U < δ-3*ε
    unfold ε
    linarith only [h₀]
  have hs : Approaches μ (chain Δ K U) W := by
    filter_upwards [hw] with ω hω
    exact fun b => (tendsto_add_atTop_iff_nat 1).mpr (hω b)
  have hs' : Approaches μ (fun n => chain Δ K U (n+1)) W := by
    filter_upwards [hs] with ω hω
    exact fun b => (tendsto_add_atTop_iff_nat 1).mpr (hω b)
  have hv := discrepancy_convergence hs' hs 2
  have hz : (∫ ω, Variation (signed W W) ω ^ 2 ∂μ.toMeasure) = 0 := by
    simp [Variation,signed]
  rw [hz] at hv
  obtain ⟨n,h₁',h₂⟩ := ((h₁.eventually hs).and
    (hv.eventually_lt_const (show (0:ℝ) < ε^2 by positivity))).exists
  exact ⟨n,ε,hε,h₁',h₂⟩

variable {I : Type*} {l : Filter I} {ν : I → FieldLaw 2} {d : I → ℝ}

theorem entry (hw : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (hn : Near μ U δ W) (hu : Meet.Restart.Regular U)
    (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ)) :
    ∀ᶠ i in l, Basin (ν i) (d i) K U δ :=
  (basin hw hn).eventually hu hν hd

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
