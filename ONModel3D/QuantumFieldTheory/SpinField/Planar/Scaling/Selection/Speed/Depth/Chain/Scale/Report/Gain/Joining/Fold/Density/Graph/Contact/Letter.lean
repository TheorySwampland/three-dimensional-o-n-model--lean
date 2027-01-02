module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Leaf
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Reader

/-! Read a labeled point at the rounded distance of its actual unit. All changes of unit use the original formal two-point functions at the same visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Critical Reference WordJet PowerSeries
open QFTInfra.Foundation (Point)
open Room (leafAt)

variable {A I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype A]
    (N : Tuning κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (site : Point 2 → I)

def letter (z : Flow.Mark.Leg) (α : I → A) : Direction :=
  Exchange.Lift.read mark
    (Relay.Positive.divisor mark U s (-(j:ℤ)) x ⌊F.period^j * z.2.1.val⌋₊)
    z.2.2 (α (site z.1))

omit [Fintype A] in
theorem distance_eq (hp : Flow.Slot.Placement F (1/3)) (g : Sphere)
    (hq : ∃ i : ℤ, g.2.val = F.period^i) :
    Ratio.distance F j (phase F N g) 0 = ⌊F.period^j * (resize (F.finer N.soft) g).2.val⌋₊ := by
  rw [Ratio.distance,zpow_add₀ F.period_pos.ne',zpow_natCast,mul_assoc,
    show (F.finer 0).val = 1 by change (F.period^0)⁻¹ = _; rw [pow_zero,inv_one],
    one_mul,point_size F N g hp hq]

omit [Fintype A] in
theorem distance_shift (g : Sphere) :
    Ratio.distance F j (phase F N (F.sink 1 g)) 0 = Ratio.distance F j (phase F N g) F.long := by
  rw [phase_at,Nat.mul_one,Ratio.distance,Ratio.distance,
    show (F.finer 0).val = 1 by change (F.period^0)⁻¹ = _; rw [pow_zero,inv_one],
    one_mul,← add_sub_assoc,time_shift]

theorem letter_point (hp : Flow.Slot.Placement F (1/3)) (g : Sphere)
    (hq : ∃ i : ℤ, g.2.val = F.period^i) (d : Fin 2) :
    Limb.place (letter F mark U s j x site) (Flow.Mark.word Direction (leafAt F N g d)) =
      fun α => Exchange.Lift.read mark (Ratio.weight F mark U s j x (phase F N g) 0) d
        (α (site g.1)) := by
  rw [Limb.place_word,Ratio.weight,distance_eq F N j hp g hq]
  change (∏ _ : Fin 1, letter F mark U s j x site
    (g.1,(resize (F.finer N.soft) g).2,d)) = _
  rw [Fin.prod_univ_one]
  rfl

theorem point_change (hp : Flow.Slot.Placement F (1/3)) (g : Sphere)
    (hq : ∃ i : ℤ, g.2.val = F.period^i)
    (hu : constantCoeff (Ratio.weight F mark U s j x (phase F N g) F.long) ≠ 0) (d : Fin 2) :
    Ratio.physical F mark U s j x (phase F N g) F.long •
        Limb.place (letter F mark U s j x site)
          (Flow.Mark.word Direction (leafAt F N (F.sink 1 g) d)) =
      Limb.place (letter F mark U s j x site) (Flow.Mark.word Direction (leafAt F N g d)) := by
  have hs : Ratio.weight F mark U s j x (phase F N (F.sink 1 g)) 0 =
      Ratio.weight F mark U s j x (phase F N g) F.long := by
    rw [Ratio.weight,Ratio.weight,distance_shift]
  rw [letter_point F N mark U s j x site hp (F.sink 1 g) (Room.power_bottom hq 1),
    letter_point F N mark U s j x site hp g hq,hs]
  exact Ratio.actual_change hu d (site g.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
