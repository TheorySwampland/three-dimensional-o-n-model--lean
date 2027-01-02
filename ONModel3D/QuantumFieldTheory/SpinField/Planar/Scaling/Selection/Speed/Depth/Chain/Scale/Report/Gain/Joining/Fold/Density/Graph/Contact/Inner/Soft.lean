module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inner.Site
import Mathlib.Tactic.Abel

/-! Pass from the smaller central point used inside the shell computation to the magnetic unit of the original leg. The unit correction is independent of the location of the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner

open Critical Network Network.Flow Finset MeasureTheory
open Flow.Mark (Space Book Leg)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open WordJet (Direction testNorm)
open PowerSeries (C coeff)
open scoped Matrix Classical Topology

variable {κ : Type} (F : Frame κ) (N : Tuning κ) (g : Sphere)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4300
open TreeJet (Model)
open Reference (Expansion)
open Room (leafAt)

variable {A I X : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s j : ℕ) (x : X) (site : Point 2 → I)
    (Q : Model (I → A)) (V : Site → Leg → (I → A) → Direction)
    (Z : Site → (I → A) → Direction) (c : Fin 2)

def start (F : Frame κ) (g : Sphere) := F.octave g.2.val - F.octave F.ends.unit.val

def soft (g : Sphere) := Ratio.physical F mark U s j x (start F g) N.soft

def distance (F : Frame κ) (j : ℕ) (g : Sphere) := ⌊F.period^j * g.2.val⌋₊

theorem start_eq (hp : Flow.Slot.Placement F (1/3)) (hg : ∃ i : ℤ, g.2.val = F.period^i) :
    Ratio.distance F j (start F g) 0 = distance F j g := by
  obtain ⟨i,hi⟩ := hg
  obtain ⟨k,hk⟩ := hp.lattice
  have h₀ : (F.finer 0).val = 1 := by
    change (F.period^0)⁻¹ = _
    rw [pow_zero,inv_one]
  rw [Ratio.distance,distance,start,h₀,one_mul,zpow_add₀ F.period_pos.ne',zpow_natCast,
    mul_assoc,zpow_sub₀ F.period_pos.ne',Flow.Slot.tuned_of_power F hi,
    Flow.Slot.tuned_of_power F hk,div_mul_cancel₀ _ F.ends.unit.property.ne']

theorem start_shift :
    Ratio.distance F j (start F g) N.soft = Ratio.distance F j (phase F N g) 0 := by
  have hs : phase F N g = start F g - N.soft := by unfold phase start; abel
  rw [hs,Ratio.distance,Ratio.distance,
    show (F.finer 0).val = 1 by change (F.period^0)⁻¹ = _; rw [pow_zero,inv_one],
    one_mul,← add_sub_assoc,time_shift]

def actual (g : Sphere) (c : Fin 2) (a : I → A) :=
  Exchange.Lift.read mark (Relay.Positive.divisor mark U s (-(j:ℤ)) x (distance F j g))
    c (a (site g.1))

local notation "M₀" => actual F mark U s j x site g c
local notation "V₀" => letter F mark U s j x site
local notation "r₀" => soft F N mark U s j x g

omit [Fintype I] in
theorem point_eq (hp : Flow.Slot.Placement F (1/3)) (hg : ∃ i : ℤ, g.2.val = F.period^i)
    (hu : PowerSeries.constantCoeff (Ratio.weight F mark U s j x (start F g) N.soft) ≠ 0) :
    r₀ • Limb.place V₀ (Flow.Mark.word Direction (leafAt F N g c)) = M₀ := by
  rw [letter_point F N mark U s j x site hp g hg]
  unfold actual
  rw [← start_eq F g j hp hg]
  rw [show Ratio.weight F mark U s j x (phase F N g) 0 =
      Ratio.weight F mark U s j x (start F g) N.soft by unfold Ratio.weight; rw [start_shift]]
  exact Ratio.actual_change hu c (site g.1)

theorem original (hp : Flow.Slot.Placement F (1/3)) (hg : ∃ i : ℤ, g.2.val = F.period^i)
    (hu : PowerSeries.constantCoeff (Ratio.weight F mark U s j x (start F g) N.soft) ≠ 0)
    (Y : Space Direction) (v : Site) :
    r₀ * sample F N mark U s j x site Q V Z g c Y v =
      Q.law (Limb.place (V v) Y * ((M₀) * Z v)) := by
  have he := evaluate_smul Q V Z (Limb.place V₀ (Flow.Mark.word Direction (leafAt F N g c))) (r₀) Y
  rw [point_eq F N g mark U s j x site c hp hg hu] at he
  rw [← evaluate_apply,← he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner
end
