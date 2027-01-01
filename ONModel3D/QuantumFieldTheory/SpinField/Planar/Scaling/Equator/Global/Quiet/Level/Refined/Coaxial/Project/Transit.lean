module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet

/-! Geometric requirements on a single moving packet, expressed entirely
before the final isometry and independent of the quantum net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Stack.Portal (Rigid place)
open Refined.Stack (Local stage probe)
open Stack.Portal (pitch)
open scoped Pointwise RealInnerProductSpace

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z y : ℂ}
    {A B : Set ℂ}

structure Transit (θ a b U s t d : ℝ) (g : Chart) (Q : ℝ → Rigid) : Prop where
  localize : ∀ w ∈ widths, ∀ r ∈ Local w, ∀ z : ℂ,
    let x := physical θ Q r z
    let L := layer a (pitch a (w-Pencil.delta)) x
    let R := layer a (pitch a (w+Pencil.delta)) x
    let J := -(a^11) < x 2
    let D := L ∧ (R ∨ J)
    let H := R ∨ (L ∧ J)
    (z ∈ stage g r b U s → L ∨ R) ∧
    (z ∈ stage g r b U t \ stage g r b U s → L ∧ ¬H) ∧
    (z ∈ probe g r b U → H ∧ ¬L) ∧
    (D → z ∉ stage g r b U s → ‖x-near a (-a)‖ < a^8 ∨ ‖x-near a a‖ < a^8)
  left : ∀ r ∈ widths, ∀ z : ℂ,
    let x := physical θ Q r z
    ‖x-near a (-a)‖ < a/10^30 → z ∉ probe g r b U ∧
      (z ∈ stage g r b U s ↔ z ∈ Stack.K g r (lead s a b))
  right : ∀ r ∈ widths, ∀ z : ℂ,
    let x := physical θ Q r z
    ‖x-near a a‖ < a/10^30 → z ∉ probe g r b U ∧
      (z ∈ stage g r b U s ↔ z ∈ Stack.K g r (trail t a b))
  advance : ∀ w ∈ widths, ∀ x : Space, ‖x‖ = 1 → 0 < gap a x →
    ∀ f : ℝ → ℂ, (∀ r ∈ widths, physical θ Q r (f r) = x) →
    ∀ e : ℝ → ℝ, ContinuousOn e widths →
      (∀ r ∈ widths, (f r ∈ Stack.half g r s ↔ 0 < e r) ∧
        (e r = 0 → 0 < Stack.ordinate g r (f r) → Stack.bearing g r (f r) = s)) →
    ∀ r ∈ Local w, ∀ r' ∈ Local w, r+d ≤ r' →
      f r ∈ stage g r b U s ∪ probe g r b U → f r' ∈ stage g r' b U s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
