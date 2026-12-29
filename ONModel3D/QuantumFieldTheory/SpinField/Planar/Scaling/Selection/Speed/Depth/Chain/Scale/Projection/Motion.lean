module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Translation.Motion
import Mathlib.Tactic.Ring

/-! In the repeated source the projection discrepancy consists of
the center motion and the centered probability correction. Every
signed row of the discrepancy has zero total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open Recovery.Layer.Band (Tree)
open Recovery.Letter
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest} {c : Spacing}
    {A : Type} [Fintype A] {L m : ℕ} {b : Law A} {e : Tag.Gain} {freq : ℝ}

theorem difference_motion (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (hK : ∀ i, K i = K 0) (B : ℕ → Observable) (n : ℕ) (σ : Ω)
    (i : Site) (a : A × Tag.Bits) :
    let P := source ν hS p c hψ b e freq hl
    let V := Flow.rate ν S p c ψ b e freq (Real.log (width L))
    let τ := StatisticalMechanics.shift (Block.center 0 (radius m L n) i) σ
    difference (radius m L n) (velocity P K V n) (adjusted P K V B n) σ i a =
      Flow.motion ν S p c ψ b e freq K L n i τ a +
        B n τ * (((Gain.stages P m K n).read σ i).mass a - (Fintype.card (A × Tag.Bits):ℝ)⁻¹) := by
  intro P V τ
  have hrow : (Gain.stages P m K n).read σ i = (Gain.stages P m K n).read τ 0 :=
    stages_repeated (source_repeated ν hS p c hψ b e freq hl) hK n σ i
  have hm : velocity P K V n σ i a = velocity P K V n τ 0 a +
      Flow.motion ν S p c ψ b e freq K L n i τ a :=
    Flow.drive_motion hS K hK L n i σ a
  change velocity P K V n σ i a -
      (velocity P K V n τ 0 a -
        B n τ * (((Gain.stages P m K n).read τ 0).mass a - (Fintype.card (A × Tag.Bits):ℝ)⁻¹)) = _
  rw [← hrow,hm]
  ring

theorem velocity_zero (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (n : ℕ) (σ : Ω) (i : Site) :
    let P := source ν hS p c hψ b e freq hl
    let V := Flow.rate ν S p c ψ b e freq (Real.log (width L))
    ∑ a, velocity P K V n σ i a = 0 := by
  intro P V
  exact Gain.Private.derivative_zero
    (fun t τ => (Tree.push K)^[n] (Flow.entrance ν S p c ψ b e freq t τ) i)
    (fun τ a => Flow.drive_deriv K
      (fun j d => (Flow.regular hS ht τ j d).2.2) n i a) σ

theorem adjusted_zero (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (B : ℕ → Observable) (n : ℕ) (σ : Ω) :
    let P := source ν hS p c hψ b e freq hl
    let V := Flow.rate ν S p c ψ b e freq (Real.log (width L))
    ∑ a, adjusted P K V B n σ a = 0 := by
  intro P V
  let Q := (Gain.stages P m K n).read σ 0
  let _ : Nonempty (A × Tag.Bits) := Q.nonempty
  have hcard : (Fintype.card (A × Tag.Bits):ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hcenter : ∑ a, (Q.mass a - (Fintype.card (A × Tag.Bits):ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib,Law.total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_inv_cancel₀ hcard,sub_self]
  change (∑ a, (velocity P K V n σ 0 a -
    B n σ * (Q.mass a - (Fintype.card (A × Tag.Bits):ℝ)⁻¹))) = 0
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hcenter,mul_zero,sub_zero]
  exact velocity_zero hS hψ hl K ht n σ 0

theorem difference_zero (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (B : ℕ → Observable) (n : ℕ) (σ : Ω) (i : Site) :
    let P := source ν hS p c hψ b e freq hl
    let V := Flow.rate ν S p c ψ b e freq (Real.log (width L))
    ∑ a, difference (radius m L n) (velocity P K V n) (adjusted P K V B n) σ i a = 0 := by
  intro P V
  let τ := StatisticalMechanics.shift (Block.center 0 (radius m L n) i) σ
  have hv : ∑ a, velocity P K V n σ i a = 0 := velocity_zero hS hψ hl K ht n σ i
  have hu : ∑ a, adjusted P K V B n τ a = 0 := adjusted_zero hS hψ hl K ht B n τ
  change (∑ a, (velocity P K V n σ i a - adjusted P K V B n τ a)) = 0
  rw [Finset.sum_sub_distrib,hv,hu,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
