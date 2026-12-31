module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At every sufficiently large fixed depth, the same restart approximates all readers in a neighborhood of the base law. -/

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


open Letter.Packet.Sensor (step Approaches)

variable {I : Type*} {l : Filter I} {ν : I → FieldLaw 2} {d : I → ℝ} {V : I → Reader A}

def Approx (l : Filter I) (ν : I → FieldLaw 2) (d : I → ℝ) (K : Channel (width m) A)
    (U : Reader A) (V : I → Reader A) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in l, cost (ν i) (V i) (chain (d i) K U j) ≤ ε

theorem approx (hw : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (hn : Near μ U δ W) (hu : Meet.Restart.Regular U)
    (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    (ht : ∀ᶠ i in l, LocalTest (ν i) (d i) K U (V i) δ) :
    Approx l ν d K U V := by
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
  intro ε hε
  filter_upwards [hn.eventually hs,hv.eventually_lt_const
    (show (0:ℝ) < ε^2/4 by positivity)] with j hj hj'
  have h₁ := iterates hu K (j+1)
  have h₂ := iterates hu K (j+1+1)
  have hh := test h₁ (constant hu) 1 hν hd (r := δ)
  simp only [pow_one] at hh
  filter_upwards [ht,hh hj,test h₂ h₁ 2 hν hd hj'] with i hi hi' hi''
  refine cost_le hε.le ((hi.bound (n := j) hi').trans ?_)
  have he : energy (ν i) (chain (d i) K U (j+1)) (chain (d i) K U j) < ε^2/4 := hi''
  linarith only [he]

theorem center (hw : Approaches μ (fun n => (step Δ K)^[n] U) W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, cost μ W (chain Δ K U j) ≤ ε := by
  have hs : Approaches μ (chain Δ K U) W := by
    filter_upwards [hw] with ω hω
    exact fun b => (tendsto_add_atTop_iff_nat 1).mpr (hω b)
  have ht : Approaches μ (fun _ => W) W := .of_forall fun _ _ => tendsto_const_nhds
  have hv := discrepancy_convergence ht hs 1
  simp only [pow_one] at hv
  have hz : (∫ ω, Variation (signed W W) ω ∂μ.toMeasure) = 0 := by
    simp [Variation,signed]
  rw [hz] at hv
  exact hv.eventually_le_const hε

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
