module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify every location and every normalization on a measured inner template. The common center cancels before the rounding to lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input

open Critical Network Network.Flow Finset MeasureTheory PowerSeries
open WordJet (Direction testNorm)
open Flow.Mark (Space Book Leg token)
open Lag.Puncture.Tile (address)
open QFTInfra.Foundation (Point)
open Lag.Endcap
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Sphere) (w : Multiset Leg)


variable (i : Fin F.ends.count)

def leg (g : Sphere) (i : Fin F.ends.count) (k : Fin (F.ends.inner i).size) : Leg :=
  (g.1 + g.2.val • (F.ends.inner i).point k,F.ends.unit*g.2,(F.ends.inner i).color k)

def batch (g : Sphere) (i : Fin F.ends.count) : Multiset Leg :=
  (univ : Finset (Fin (F.ends.inner i).size)).val.map (leg F g i)

theorem point (a : Spacing) (k : Fin (F.ends.inner i).size) :
    location a g.1 (leg F g i k) = Decay.sites F a g.2 i k := by
  simp only [leg,location,add_sub_cancel_left,Decay.sites]

theorem positions (a : Spacing) :
    support a g.1 (batch F g i) = Template.sites (Decay.sites F a g.2 i) := by
  ext z
  simp only [support,batch,Multiset.map_map,Multiset.mem_toFinset,Multiset.mem_map,
    Finset.mem_val,Finset.mem_univ,true_and,Function.comp_apply,point,Template.sites,mem_image]

omit [Fintype A] in
theorem stamped (a : Spacing) :
    letters mark a g.1 (batch F g i) (Template.sites (Decay.sites F a g.2 i)) =
      Template.letters mark (Decay.sites F a g.2 i) (F.ends.inner i).color := by
  funext z
  rw [letters,batch,Multiset.map_map]
  change (∏ k, if h : location a g.1 (leg F g i k) ∈ Template.sites (Decay.sites F a g.2 i)
    then mark (leg F g i k).2.2 (z ⟨_,h⟩) else 0) = _
  refine prod_congr rfl fun k _ => ?_
  have hh : location a g.1 (leg F g i k) ∈ Template.sites (Decay.sites F a g.2 i) := by
    rw [point]
    exact mem_image_of_mem _ (mem_univ k)
  rw [dite_eq_left hh]
  exact congrArg (mark ((F.ends.inner i).color k) ∘ z) (Subtype.ext (point F g i a k))

theorem denominator (a : Spacing) :
    ((batch F g i).map fun l => Relay.Positive.divisor mark U s (-(j:ℤ)) x
      ⌊l.2.1.val/a.val⌋₊).prod =
    ∏ _i : Fin (F.ends.inner i).size, Relay.Positive.divisor mark U s (-(j:ℤ)) x
      (Decay.unit F a g.2) := by
  rw [batch,Multiset.map_map]
  change (∏ k, Relay.Positive.divisor mark U s (-(j:ℤ)) x ⌊(leg F g i k).2.1.val/a.val⌋₊) = _
  refine prod_congr rfl fun k _ => ?_
  simp only [leg,spacing_mul,mul_comm F.ends.unit.val,Decay.unit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
