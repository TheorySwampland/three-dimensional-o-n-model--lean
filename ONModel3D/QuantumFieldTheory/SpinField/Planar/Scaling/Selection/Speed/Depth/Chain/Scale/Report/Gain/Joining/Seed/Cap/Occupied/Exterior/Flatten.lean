module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Place

/-! Flatten a refined exterior array using the order symmetry of the measured table, without changing the domain of the opposite observation. -/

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

open Letter.Period.Magnetic.Recovery.Seed (Normal)
open Precision.Visit (joinIndex flatten_nodes flatten_word)

theorem Admits.nested (h : Admits D B θ o hA hu R) {s : ℝ} (L : Layout F s v n)
    (H : Layout F u s k) (hs : s < 1/2) (x : Fin (n*k) → Mass F u) :
    R (L.product θ hA hs (fun i => H.product θ hA hu
      (fun j => x (finProdFinEquiv (i,j))))) =
    R ((together L H).product θ hA hu x) := by
  obtain ⟨t,ht⟩ := h.tested
  have ha := Normal.chain (m := fun _ => k) (joinIndex n k)
    (product_normal L θ hA hs) (fun _ => product_normal H θ hA hu)
  simp only [ht]
  refine separate_eq θ (ha t) (product_normal (together L H) θ hA hu t) ?_ x
  intro w
  change Letter.Period.Magnetic.N.eval _ (L.product θ hA hs (fun i => H.product θ hA hu
      (fun j => Slot.point θ (w (finProdFinEquiv (i,j)))))) t =
    Letter.Period.Magnetic.N.eval _ ((together L H).product θ hA hu (fun i => Slot.point θ (w i))) t
  simp only [Letter.Period.Magnetic.Placement.Layout.product_point,← ht]
  exact h.order _ _ (flatten_nodes L H w)

theorem Admits.array (h : Admits D B θ o hA hu R) {s : ℝ} (L : Layout F s v n)
    (H : Layout F u s k) (hs : s < 1/2) {A : Type} (Y : A → Mass F u) (x : Fin n → Fin k → A) :
    R (L.product θ hA hs (fun i => H.product θ hA hu (Y ∘ x i))) =
    R ((together L H).product θ hA hu (Y ∘ flatten_word x)) := by
  simpa only [Function.comp_def,flatten_word,Equiv.symm_apply_apply] using
    h.nested L H hs (Y ∘ flatten_word x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior
end
