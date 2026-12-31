module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Basin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Field
import Mathlib.Tactic.Linarith

/-! Sum all changes after the finite entry time. The common limiting reader stays strictly inside the trial region. -/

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

theorem Basin.iterates (h : Basin μ Δ K U δ)
    (hμ : ConformalLaw μ Δ) (ho : Interaction.OrthogonalLaw μ)
    (hi : Meet.Mixing.Interior K) (hk : Symmetry.Compatible β K)
    (hu : Meet.Restart.Tight U) (he : Turns β U) (hm : Margin K a) (ha : a < 1/2)
    (ht : Trial μ Δ K β U δ) :
    (∀ b : A, Summable fun n : ℕ =>
      ∫ ω, |(((step Δ K)^[n+2] U).law ω).mass b -
        (((step Δ K)^[n+1] U).law ω).mass b| ∂μ.toMeasure) ∧
    (∀ W, Approaches μ (fun n => (step Δ K)^[n] U) W → Near μ U δ W) := by
  have he' : Symmetry.Covariant β U := he
  have hs (n : ℕ) : Symmetry.Almost β μ (chain Δ K U n) :=
    .of_forall fun ω g => he'.iterate hi hk Δ (n+1) g ω
  obtain ⟨N,ε,hε,hN⟩ := h.tail fun n hn hp =>
    ht.contract hμ (approximates hμ ho ha β)
      (hm.iterate ha.le hu _ _) (hm.iterate ha.le hu _ _)
      (at_origin (hs _)) (at_origin (hs _)) hn hp
  constructor
  · intro b
    have hg := summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    apply (summable_nat_add_iff N).mp
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => abs_nonneg _)
      (fun n => ?_) (hg.mul_left ε)
    refine le_trans ?_ (hN n).2
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (discrepancy_integrable μ (chain Δ K U (n+N+1)) (chain Δ K U (n+N)))
        (.of_forall fun ω => ?_)
    exact Finset.single_le_sum (f := fun j => |signed (chain Δ K U (n+N+1))
      (chain Δ K U (n+N)) ω j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  intro W hw
  have hv : Approaches μ (fun _ => U) U :=
    .of_forall fun _ _ => tendsto_const_nhds
  have hl := discrepancy_convergence hw hv 1
  simp only [pow_one] at hl
  apply lt_of_le_of_lt _ (sub_lt_self δ hε)
  refine le_of_tendsto' ((tendsto_add_atTop_iff_nat (N+1)).mpr hl) fun n => ?_
  rw [← Nat.add_assoc]
  exact (hN n).1

theorem same (h : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (g : Approaches μ (fun n => (step Δ K)^[n] U) P) :
    ∀ᵐ ω ∂μ.toMeasure, W.law ω = P.law ω := by
  filter_upwards [h,g] with ω hw hp
  ext b
  exact tendsto_nhds_unique (hw b) (hp b)

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
