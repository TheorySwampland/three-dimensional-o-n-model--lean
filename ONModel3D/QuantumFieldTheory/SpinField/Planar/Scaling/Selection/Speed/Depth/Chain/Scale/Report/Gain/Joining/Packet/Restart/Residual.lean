module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Stable
import Mathlib.Tactic.Linarith

/-! Test an approximate fixed reader by its next update. Only the two tested readers need to lie in the contraction region. -/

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

theorem integrable (μ : FieldLaw 2) (P Q : Reader A) :
    Integrable (fun ω => Variation (signed P Q) ω ^ 2) μ.toMeasure := by
  have hm := (discrepancy_integrable μ P Q).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mp (MemLp.of_bound hm 2 (.of_forall fun ω => ?_))
  rw [Real.norm_of_nonneg (variation_nonneg _ _)]
  exact discrepancy _ _

theorem energy_triangle (μ : FieldLaw 2) (P Q U : Reader A) :
    energy μ P U ≤ 2 * energy μ P Q + 2 * energy μ Q U := by
  unfold energy
  have hp := (integrable μ P Q).const_mul 2
  have hq := (integrable μ Q U).const_mul 2
  rw [← integral_const_mul,← integral_const_mul,← integral_add hp hq]
  refine integral_mono (integrable μ P U) (hp.add hq) fun ω => ?_
  have h : Variation (signed P U) ω ≤ Variation (signed P Q) ω + Variation (signed Q U) ω := by
    simp only [Variation,signed,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  refine (pow_le_pow_left₀ (variation_nonneg _ _) h 2).trans ?_
  linarith only [sq_nonneg (Variation (signed P Q) ω - Variation (signed Q U) ω)]

def LocalTest (μ : FieldLaw 2) (Δ : ℝ) (K : Channel (width m) A)
    (U W : Reader A) (δ : ℝ) : Prop :=
  (∀ᵐ ω ∂μ.toMeasure, W.law ω = (step Δ K W).law ω) ∧
    ∀ n, Near μ U δ (chain Δ K U n) → Letter.Packet.Field.Contracts μ Δ K W (chain Δ K U n)

theorem Stable.test [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (h : Stable μ Δ K q β U W a u κ δ)
    (hμ : ConformalLaw μ Δ) (ho : Interaction.OrthogonalLaw μ)
    (hi : Meet.Mixing.Interior K) (hk : Symmetry.Compatible β K)
    (hu : Meet.Restart.Tight U) (he : Turns β U) (ht : Trial μ Δ K β U δ) :
    LocalTest μ Δ K U W δ := by
  refine ⟨h.actual.fixed,fun n hn => ?_⟩
  have he' : Symmetry.Covariant β U := he
  have hs : Symmetry.Almost β μ (chain Δ K U n) :=
    .of_forall fun ω g => he'.iterate hi hk Δ (n+1) g ω
  exact ht.contract hμ (approximates hμ ho h.actual.narrow β) h.actual.inside
    (h.actual.margin.iterate h.actual.narrow.le hu Δ n)
    (at_origin h.equivariant) (at_origin hs) h.near hn

theorem LocalTest.bound (h : LocalTest μ Δ K U W δ)
    (hn : Near μ U δ (chain Δ K U n)) :
    energy μ W (chain Δ K U n) ≤ 4*energy μ (chain Δ K U (n+1)) (chain Δ K U n) := by
  let P := chain Δ K U n
  have hh : energy μ W (chain Δ K U (n+1)) ≤ energy μ W P / 4 := by
    refine le_trans (le_of_eq ?_) (h.2 n hn)
    rw [show chain Δ K U (n+1) = step Δ K P from Function.iterate_succ_apply' _ _ _]
    refine integral_congr_ae ?_
    filter_upwards [h.1] with ω hω
    simp only [Variation,signed,hω,P]
  change energy μ W P ≤ 4*energy μ (chain Δ K U (n+1)) P
  linarith only [energy_triangle μ W (chain Δ K U (n+1)) P,hh]

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
