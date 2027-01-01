module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The magnetic price holds in all positive backgrounds, including the inner radial truncations. -/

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

theorem full (hf : PositiveSource f B) :
    Paid (F.region 0 (wall S b)) (F.site f) X (nominal R ε) := by
  have hh := h.probe.full (h.small.trans (h.stage.right.2.trans h.span)) h.small_wall hf 0
  rw [shift_zero] at hh
  exact hh.mono h.budget.price

theorem charged (hf : PositiveSource f B) : Remove.Charged F f z X (nominal R ε) R := by
  have hi := F.region_mono 0 h.stage.tiny
  exact ⟨(h.full hf).extend hi,fun s _ =>
    (h.full ((hf.blank F (Outer.hole R) z).removed F s 0)).extend hi⟩

theorem magnetic (hf : PositiveSource f B) :
    Paid (F.region 0 (wall S b)) (F.site f) (X - masked F X (R^(-A)) f) (error R) := by
  have hu := h.direction.2.trans h.span
  have ht := h.probe.opened (h.small.trans h.radius)
    (by linarith only [hu,h.small_wall]) hf 0
  rw [shift_zero] at ht
  exact (ht.mono h.budget.open_cost).extend (F.region_mono 0 hu)

theorem pole_nonneg : 0 ≤ cutCost R ε A := by
  have hp := zero_lt_one.trans_le h.budget.big
  unfold cutCost nominal
  positivity

end Opening

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
