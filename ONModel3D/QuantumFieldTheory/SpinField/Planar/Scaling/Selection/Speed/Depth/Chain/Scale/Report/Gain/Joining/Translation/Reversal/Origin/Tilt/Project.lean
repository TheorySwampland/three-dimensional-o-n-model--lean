module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Output

/-! Collect the entire inverse column on each displayed subdomain. The reduced integral uses the same physical trial and a private response independent of the subdomain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset hiding expect
open Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Translation (Tilt)
open Precision.Chart (represents exposed)
open Support (Space Fiber)
open Precision.Circuit
open scoped Classical Topology

variable {κ A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} {F : Frame κ} {r u τ : ℝ} {θ : Wide}
    {o : F.Tables} {X V R : Finset Site} {T : Tilt (Word A m)}

variable (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => Space F (r/2) r {0}) ℝ)
    (q : ↥V → Word A m → Space F (r/2) r {0}) (L : Word A m → Law A)
    (G : Site → A → Space F (r/2) r {0})
    (hr : represents O L q (fun i => Precision.Chart.price T τ i.val) (fun i => G i.val))
    (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = exposed T τ V x)
    (he : ∀ i : ↥V, ∑ w, q i w = blank F θ r)

include hr he hq in
omit [Nonempty A] [MeasurableSingletonClass A] in
set_option maxHeartbeats 1200000 in
theorem project {Y : Table.Map (Fiber F u r X)} {Z : Table.Map (Fiber F u r V)}
    (hr₀ : 0 < r) (hu : r/2 ≤ u) (hA : 1 ≤ F.protect) (hs : r/2 < 1/2)
    (hx : X ⊆ V) (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hy : Exterior.Reading θ o Placement.empty ((N.eval _).flip Y))
    (hz : Exterior.Reading θ o Placement.empty ((N.eval _).flip Z))
    (ho : Displays θ Z O) {P : (↥X → A) → ℝ}
    (hP : ∀ c, P c = O (fun i => pad θ X (fun j => G j.val (c j)) i.val))
    (g : Site → A → ℝ) (hg : ∀ z ∉ X, ∀ a, g z a = 1) :
    sumRead P g =
      read (factor T τ V) (fun x => exposed T τ V x * privateMean L g x) (visible V X) := by
  rw [← source O q L G hr hq he g hg,← padded hr₀ hu hA hs hx hi hy hz ho]
  change _ = sectionMap hr₀ hu hA hs θ Y (fun i => ∑ c, g i.val c • G i.val c)
  rw [Precision.Chart.graph_sum (J := fun _ : ↥X => A) (sectionMap hr₀ hu hA hs θ Y)
    (fun i => G i.val) (fun i => g i.val)]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_comm,hP,padded hr₀ hu hA hs hx hi hy hz ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
