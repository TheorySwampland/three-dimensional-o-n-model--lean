module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Penalty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The physical coarse readings bound the expected minimum, with strict room for a neighborhood of the limit law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {X Z : Ω → Slot I J → ℝ}

structure Tests (ν : ProbabilityMeasure Ω) (X Z : Ω → Slot I J → ℝ)
    (D t V τ : ℝ) : Prop where
  continuous : Continuous Z
  main : (∫ σ, Normalize.power (Z σ) ∂ν.toMeasure) ≤ D/64
  energy : (∫ σ, (Normalize.energy (Z σ)-1)^2 ∂ν.toMeasure) ≤ ((t/2)^2)^2
  fourth : (∫ σ, ‖Z σ‖^4 ∂ν.toMeasure) ≤ V/64
  near : (∫ σ, ‖X σ-Z σ‖^2 ∂ν.toMeasure) ≤ τ/256

theorem average (h : Tests ν X Z D t V τ)
    (hD : 0 < D) (ht : 0 < t) (hV : 0 < V) (hτ : 0 < τ)
    (hx : Continuous X) :
    Integrable (fun σ => penalty D t V τ (X σ) (Z σ)) ν.toMeasure ∧
      (∫ σ, penalty D t V τ (X σ) (Z σ) ∂ν.toMeasure) ≤ 7/64 := by
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := (hi (Normalize.continuous_power h.continuous)).div_const D
  have h₂ := (hi (((Normalize.continuous_energy h.continuous).sub
    (continuous_const (y := (1:ℝ)))).pow 2)).div_const ((t^2)^2)
  have h₃ := (hi (h.continuous.norm.pow 4)).div_const V
  have h₄ := ((hi ((hx.sub h.continuous).norm.pow 2)).const_mul 4).div_const τ
  refine ⟨((h₁.add h₂).add h₃).add h₄,?_⟩
  unfold penalty fee
  erw [integral_add ((h₁.add h₂).add h₃) h₄,integral_add' (h₁.add h₂) h₃,
    integral_add' h₁ h₂]
  simp only [Pi.pow_apply,Pi.sub_apply,integral_div,integral_const_mul]
  have hh : ((t/2)^2)^2 = (t^2)^2/16 := by ring
  refine (add_le_add (add_le_add (add_le_add
      (div_le_div_of_nonneg_right h.main hD.le)
      (div_le_div_of_nonneg_right (h.energy.trans_eq hh) (sq_nonneg _)))
      (div_le_div_of_nonneg_right h.fourth hV.le))
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 4)) hτ.le)).trans_eq ?_
  field_simp
  ring

theorem small (h : Tests ν X Z D t V τ)
    (hD : 0 < D) (ht : 0 < t) (hV : 0 < V) (hτ : 0 < τ)
    (hx : Continuous X) (hh : ∀ σ, ‖X σ‖ ≤ H)
    {M : (Slot I J → ℝ) → Slot I J → ℝ}
    (hc : Continuous fun x => penalty D t V τ x (M x))
    (hb : ∀ x, ‖x‖ ≤ H → ∀ y, penalty D t V τ x (M x) ≤ 4*penalty D t V τ x y + 5/32) :
    (∫ σ, penalty D t V τ (X σ) (M (X σ)) ∂ν.toMeasure) ≤ 3/4 := by
  obtain ⟨hp,hi⟩ := average h hD ht hV hτ hx
  have ha := (hc.comp hx).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  refine (integral_mono ha ((hp.const_mul 4).add (integrable_const (5/32:ℝ)))
    (fun σ => hb (X σ) (hh σ) (Z σ))).trans ?_
  rw [integral_add' (hp.const_mul 4) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  linarith only [hi]

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
