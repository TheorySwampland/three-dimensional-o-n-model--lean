module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the scalar chain at the larger of the physical and comparison apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open scoped Classical

namespace Opening

variable (h : Opening F S z ω X a l q x b u R ε U C A)
include h

theorem scalar_pole :
    Pole F S.P b z (corrected F a (max u (R^(-A))) (R^(-A)) z ω) (cutCost R ε A) := by
  let r := R^(-A)
  have hr : r ∈ Icc l b := h.direction
  have ht : max u r ∈ Icc l b :=
    ⟨hr.1.trans (le_max_right ..),max_le h.stage.left.2 hr.2⟩
  have hs := h.stage.aperture.2
  have hb : b ≤ 1 := by linarith only [hs]
  have h₀ := h.stage.ready.extend hr.1 (by linarith only [hs,hr.2])
  have h₁ : Post F S.P b z (Expansion.spin F r z) (bill F S.P r (F.point 0)) :=
    Tail.post h₀ hr.2 (Source.Insertion.point_bounded h₀.smooth _)
      (Frame.point_support h₀.smooth (h₀.point ⟨h₀.room,le_rfl⟩).1) z
  have h₂ := h.stage.ready.extend ht.1 (by linarith only [ht.2,hs])
  have hp := h.stage.slice.chain S.T _ ⟨ht.1,ht.2.trans hb⟩ (max u r)
    ⟨le_rfl,by linarith only [h.stage.ready.positive,ht.1]⟩
  have h₃ : Post F S.P b z (Expansion.bulk F a (max u r) z) (bill F S.P (max u r) (a⁻¹ • F.A)) :=
    Tail.post h₂ ht.2 (hp.prepared.scalar.bounded.smul _) (fun _ _ e =>
      congrArg (a⁻¹ * ·) (hp.prepared.inner_scalar e)) z
  have hc := Expansion.counter_le h.stage.slice (h.stage.unit z (by simp))
    ⟨hr.1,le_max_right u r⟩ (ht.2.trans hb) S.T
  refine ⟨_,_,_,_,_,h₃,h₁,?_,fun _ => rfl⟩
  exact (Expansion.budget_le h₂ hp h.stage.slice.size h₀.positive
    (le_max_right ..) S.field (Expansion.spin_le h₀) h₁.posted.nonneg hc).trans
    (mul_le_mul_of_nonneg_right h.budget.high (rpow_nonneg h₀.positive.le _))

theorem scalar (hf : PositiveSource f B) (hr : Cloud.Regular f (F.position z) S.σ S.H b) :
    Paid (F.region z (wall S b)) (F.site f) (actual F a u z ω f) (nominal R ε) ∧
    Paid (F.region z (wall S b)) (F.site f)
      (actual F a u z ω f - corrected F a (max u (R^(-A))) (R^(-A)) z ω f) (error R) := by
  have hc := Expansion.comparison h.stage.slice h.stage.ready rfl h.small_wall
    S.exponent h.stage.slow S.edge S.pos hf S.holder hr (h.stage.unit _ (by simp)) h.stage.left
  exact ⟨hc.1.mono h.budget.scalar,(hc.2 _ h.direction).mono h.budget.change⟩

end Opening

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
