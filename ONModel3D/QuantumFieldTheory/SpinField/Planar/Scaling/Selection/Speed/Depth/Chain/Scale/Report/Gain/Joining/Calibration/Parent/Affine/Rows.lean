module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Kernel

/-! Sum both packet records over the same input letters and transported missing sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Support (Space Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Precision (Activity)
open Precision.Raise (marked kernel laws applyRows child_free child_cover Covered)
open Precision.Lift (restoreSum)

variable {κ A : Type} {F : Frame κ} {u r H δ t : ℝ} {m n : ℕ}
    {X Y X' Y' B B' : Finset Site} {D E : Finset (Finset Site)}
    {η : Wide} {g : Group3} {z : Site} {β : Group3 →* Equiv.Perm A}
variable [Fintype A] (p : Packet H D) (q : Packet H E)
    (hY : Y.image (travel g z) = Y') (hD : Turn.Draw.carry (fine m g z) D = E)
    (a : A) {P L : Site → Word A m → Law A}
    (hp : Natural β t P) (hl : Natural β t L)
    {M : Finset ↥Y} {M' : Finset ↥Y'}
    (hm : ∀ i, i ∈ M ↔ along hY i ∈ M')
local notation "J" => zone m t

def rows (s : Cluster.Scheme F u r H δ m n) (η : Wide) (t : ℝ)
    (p : Packet H D) (a : A) (P L : Site → Word A m → Law A)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hf : ∃ k : ℤ, r = F.period^k)
    (hy : Precision.Circuit.Fits m u r δ Y D) (d : Entries A F (r*(1/2+δ)) r)
    (U : A → Slot.Mass F u) (M : Finset ↥Y) :=
  applyRows M (laws (zone m t) a P Y p) (laws (zone m t) a L Y p)
    (Precision.Circuit.raw s η p ht (child_free (zone m t) Y D) hr hf hy (child_cover (zone m t) Y D) d U)

include hp hl hm hD in
theorem compare (s : Cluster.Scheme F u r H δ m n)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hf : ∃ k : ℤ, r = F.period^k)
    (hy : Precision.Circuit.Fits m u r δ Y D) (hy' : Precision.Circuit.Fits m u r δ Y' E)
    {d : Entries A F (r*(1/2+δ)) r} {U : A → Slot.Mass F u}
    (hu : Uniform β η d) (hv : Symmetry.Spatial.Strong β η U) :
    Duo η β g z (rows s η t p a P L ht hr hf hy d U M)
      (rows s η t q a P L ht hr hf hy' d U M') := by
  intro c c' hcc
  unfold rows applyRows
  refine total (transfer p q (child_free J _ _) (child_free J _ _) a
    (β g) hD (shifted_children (t := t) hY hD)) (fun x => ?_)
  rw [transport_kernel p q hY hD a hp hl hm x hcc]
  exact (raw s p q ht (child_free _ _ _) (child_free _ _ _) hr hf hy hy'
    (child_cover _ _ _) (child_cover _ _ _) a hD (shifted_children hY hD) d hu U hv x).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
