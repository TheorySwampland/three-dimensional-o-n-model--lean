module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Domain

/-! A pointwise test with all other positions fixed suffices to change every retained slot modulo its ordinary exterior readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior

open Network Network.Flow Finset MeasureTheory Critical Reference
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Admissible Represents Moments)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Letter.Period.Magnetic.Recovery
open Network.Flow.Slot (Mass Local)
open Precision.Visit (Same together displacement)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v q B Δ : ℝ} {n k : ℕ}
    {D : Set (Point 2)} {L : Layout F u v n}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} {R : Mass F v →L[ℝ] ℝ}

open Letter.Period.Magnetic.Initial.Place (mixed)
open Mark.Tree (nodes)

structure Admits (D : Set (Point 2)) (B : ℝ) (θ : Wide) (o : F.Tables) (hA : 1 ≤ F.protect)
    (hu : u < 1/2) (R : Mass F v →L[ℝ] ℝ) : Prop where
  tested : Tested R
  order : ∀ x y : Slot.Local F v, nodes x.val = nodes y.val →
    R (Slot.point θ x) = R (Slot.point θ y)
  localize : ∀ {n : ℕ} (L : Layout F u v n), Inside D B L →
    ∀ (x : Fin n → Slot.Local F u) (i : Fin n) (a b : Mass F u), Same θ o hA hu a b →
      R (L.product θ hA hu (Function.update (Slot.point θ ∘ x) i a)) =
      R (L.product θ hA hu (Function.update (Slot.point θ ∘ x) i b))

theorem Admits.separate (h : Admits D B θ o hA hu R) (L : Layout F u v n) :
    Separate (fun x => R (L.product θ hA hu x)) := by
  obtain ⟨t,ht⟩ := h.tested
  simp only [ht]
  exact product_normal L θ hA hu t

theorem Admits.product (h : Admits D B θ o hA hu R) (hL : Inside D B L)
    {X Y : Fin n → Mass F u} (he : ∀ i, Same θ o hA hu (X i) (Y i)) :
    R (L.product θ hA hu X) = R (L.product θ hA hu Y) := by
  let P := R.compContinuousMultilinearMap (L.product θ hA hu)
  refine Precision.Chart.replace_all P X Y fun z i => ?_
  exact mixed θ i (X i) (Y i) (h.separate L) (h.separate L)
    (fun x => h.localize L hL x i _ _ (he i)) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior
end
