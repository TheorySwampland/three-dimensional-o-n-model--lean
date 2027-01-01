module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Join

/-! Compare both cases of the actual signed remainder on a matching plane packet. -/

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

open Turn.Draw (Mark Marked transport relabel output)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Lift (marker)

variable {X Y Z : Finset Site} {D E V : Finset (Finset Site)} {g : Group3}
    {m : ℕ} {H : ℝ} {z : Site}
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r δ t : ℝ} {n : ℕ}
    {η : Wide} {β : Group3 →* Equiv.Perm A}
    (s : Cluster.Scheme F u r H δ m n)
    (a : A) {P L : Site → Word A m → Law A}
    (hp : Natural β t P) (hl : Natural β t L)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hf : ∃ k : ℤ, r = F.period^k)
    {d : Entries A F (r*(1/2+δ)) r} {U : A → Slot.Mass F u}
    (hu : Uniform β η d) (hv : Symmetry.Spatial.Strong β η U)
    {w : Mark D} (hw : Turn.Draw.Cluster m H w)
    (hw' : Turn.Draw.Cluster m H (transport (fine m g z) w))
    (h : X.image (travel g z) = Y)

include hp hl hu hv h
variable {q : ℝ} {x : Bundle.Pair F u r} (hx : Background η q x)
    {p : Law A} (hs : ∀ k a, p.mass (β k a) = p.mass a)
include hx hs

include hw hw' in
theorem remainder (hx₀ : output m w = X)
    (hy₀ : output m (transport (fine m g z) w) = Y) :
    Duo η β g z
      (Precision.Circuit.value s η (zone m t) a P L ht hr hf d U X x (array p) q X ⟨D,w⟩)
      (Precision.Circuit.value s η (zone m t) a P L ht hr hf d U Y x (array p) q Y
        (relabel (fine m g z) ⟨D,w⟩)) := by
  subst X Y
  unfold relabel
  rw [Precision.Circuit.value,Precision.Circuit.value,dite_eq_left (And.intro hw rfl),
    dite_eq_left (And.intro hw' rfl)]
  by_cases hD : Register.size D = 1
  · have hE := (Turn.Draw.carry_size (fine m g z) D).trans hD
    rw [dite_eq_left hD,dite_eq_left hE]
    exact cross s a hp hl ht hr hf hu hv hw hw' h hD hE rfl rfl
  have hE : Register.size (Turn.Draw.carry (fine m g z) D) ≠ 1 := by rwa [Turn.Draw.carry_size]
  rw [dite_eq_right hD,dite_eq_right hE]
  exact joined s a hp hl ht hr hf hu hv hw hw' h hx hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
