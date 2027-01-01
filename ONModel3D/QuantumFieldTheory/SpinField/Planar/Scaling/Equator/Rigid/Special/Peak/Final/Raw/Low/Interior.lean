module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interior estimates for the difference of normalized ring
integrals. At very small radius each member is estimated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open scoped ContDiff
open Leibniz (Bounded)

variable {D A A' H τ L E C K G F : ℝ}

structure Covered (d : Data) (R ℓ D A H : ℝ) : Prop where
  valid : d.Valid
  mask : Unmasked d
  depth : deep d
  large : 10^8 ≤ ℓ
  radius : 0 < R
  small : R ≤ ℓ/10^7
  positive : 0 ≤ A
  remainder : 0 ≤ H
  field : ∀ u ∈ Icc (0:ℝ) 1, ∀ x : Point 2, ‖x‖ ∈ Icc (R/20) (20*R) →
    Box d u R ℓ x ∧ Budgeted d u R ℓ x D A H

def price (s R ℓ A A' H : ℝ) :=
  if 10^6*s ≤ R then costDiff s ℓ A A' H else A+H+(A'+H)

variable (b : Covered d R ℓ D A H) (c : Covered (vary d τ) R ℓ D A' H)
include b c

theorem price_nonneg : 0 ≤ price d.s R ℓ A A' H := by
  have := b.positive
  have := c.positive
  have := b.remainder
  have := b.valid.curve
  unfold price costDiff boost
  split <;> positivity

theorem uniform_local (h : Coeff F G L E K) (hs : d.s/2 ≤ τ) (ht : τ ≤ d.s) :
    LocalBound d (vary d τ) R (constant F G E K*R*price d.s R ℓ A A' H*cost R) := by
  intro u hu x hx
  obtain ⟨p,hp⟩ := b.field _ hu _ hx
  obtain ⟨q,hq⟩ := c.field _ hu _ hx
  rw [price]
  split
  · rename_i hr
    exact h.both p q b.mask c.mask b.depth c.depth hp hq b.positive c.positive b.remainder hs ht hr
  refine (abs_sub _ _).trans ((add_le_add
    (h.alone p b.mask hp b.positive b.remainder)
    (h.alone q c.mask hq c.positive c.remainder)).trans_eq ?_)
  ring

omit b c in
theorem interior :
    ∃ C > (0:ℝ), ∀ {d : Data} {R ℓ D A A' H τ : ℝ},
      Covered d R ℓ D A H → Covered (vary d τ) R ℓ D A' H →
      d.s/2 ≤ τ → τ ≤ d.s →
      |d.band R/d.s - (vary d τ).band R/τ| ≤
        C*ℓ^4*R^(7/8:ℝ)*price d.s R ℓ A A' H := by
  obtain ⟨F,G,L,E,K,h⟩ := coeff
  obtain ⟨C,hC,hc⟩ := combine
  have hp := h.positive
  have hi := zero_lt_one.trans_le hC
  refine ⟨C*constant F G E K*10^24,by positivity,?_⟩
  intro d R ℓ D A A' H τ b c hs ht
  have hv := price_nonneg b c
  have hr := b.radius
  have ht' := cost_pos hr
  exact (hc b.valid c.valid hr (by positivity) (uniform_local b c h hs ht)).trans
    (scaled hr (by linarith only [b.large]) (by linarith only [b.small,b.large])
      hi.le hp.le hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
