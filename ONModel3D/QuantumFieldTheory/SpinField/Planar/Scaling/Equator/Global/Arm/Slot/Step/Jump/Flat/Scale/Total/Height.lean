module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Total.Corner
import Mathlib.Tactic.Linarith

/-! Raise the upper cut at fixed lower depth. On the original
lower wall the conditional cost can only decrease. Removing the
lower wall then preserves the comparison between angular integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

open Incidence

/-- The angular action at a fixed upper height. -/
def cost (S : Finset Sweep.Site → ℝ) (A H k : ℝ) :=
  ∫ b in Ioo 0 k, Near.row S H A b

theorem height_mono (hs : StripEntropy S M) {R : ℝ} (hr : R ≤ H) (T A k : ℝ) :
    W S T R 0 A (2*A) (Path.straight k) ≤ W S T H 0 A (2*A) (Path.straight k) := by
  have hf := (Near.profile H k).1
  refine integral_mono (integrable_F hs.site hf _ _ _ _ _) (integrable_F hs.site hf _ _ _ _ _)
    fun a => ?_
  have hi := integrable_pBase hs.site T 0 a (-T) 0
  refine integral_mono (hi.sub (integrable_pNeg hs.site T R 0 a hf (-T) 0))
    (hi.sub (integrable_pNeg hs.site T H 0 a hf (-T) 0)) fun y => ?_
  refine sub_le_sub_left (inside_antitone hs.submod hs.site (measurable_J T R 0 a hf)
    (measurable_J T H 0 a hf) (union_subset_union (Subset.refl _) ?_) _) _
  exact fun _ hw => ⟨hw.1,hw.2.1.trans_le hr,hw.2.2⟩

theorem truncate (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (ha : 0 < A)
    {R : ℝ} (hr : 0 < R) (hH : R ≤ H) (hk : k ∈ Ioc (0:ℝ) (1/100)) (hp : p ∈ Ioo 0 k) :
    cost S A R k ≤ A * (4 * sin p * Erase.tail S 0) +
      ∫ b in Ioo p k, Near.row S H A b := by
  have hl := (Near.full hs he hK hh ha hr hk).2
  have hu := (Near.action_from hs ha (hr.trans_le hH) hp.1 hp.2.le (Near.acute hk).2.le).2
  refine le_of_tendsto_of_tendsto hl (hu.const_add _) ?_
  filter_upwards [eventually_ge_atTop (H / sin p)] with T hT
  have hs₁ := height_mono hs hH T A k
  have hs₂ := Near.initial hs he hK hh ha (hr.trans_le hH)
    (show p ∈ Ioc (0:ℝ) (1/100) from ⟨hp.1,hp.2.le.trans hk.2⟩) hT
  linarith only [hs₁,hs₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total
end
