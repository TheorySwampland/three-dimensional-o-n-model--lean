module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Choice

/-! Sum over both complete catalogues without identifying their private truncation radii. -/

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

variable {q : ℝ} {x : Bundle.Pair F u r} (hx : Background η q x)
    {p : Law A} (hs : ∀ k a, p.mass (β k a) = p.mass a)
include hx hs

include hp hl hu hv in
theorem complete {S S' : Finset (Finset Site)}
    (h : X.image (travel g z) = Y)
    (h₁ : Turn.Draw.Covers m H X S) (h₂ : Turn.Draw.Covers m H Y S') :
    Duo η β g z
      (∑ e ∈ Turn.Draw.choices m H S X, Turn.Draw.price e.1 •
        Precision.Circuit.value s η (zone m t) a P L ht hr hf d U X x (array p) q X e)
      (∑ e ∈ Turn.Draw.choices m H S' Y, Turn.Draw.price e.1 •
        Precision.Circuit.value s η (zone m t) a P L ht hr hf d U Y x (array p) q Y e) := by
  refine Duo.sum (choices h h₁ h₂) ?_
  rintro ⟨⟨D,w⟩,he⟩ c c' hcc
  obtain ⟨_,hw,hX⟩ := Turn.Draw.mem_choices.mp he
  have hw' := (cluster m g z w).mpr hw
  have hY := (Turn.Draw.output_image (project m g z) w).trans
    ((congrArg (fun V : Finset Site => V.image (travel g z)) hX).trans h)
  simp only [Pi.smul_apply]
  have hh := remainder s a hp hl ht hr hf hu hv hw hw' h hx hs hX hY c c' hcc
  have hb := hh.smul (Turn.Draw.price (Turn.Draw.carry (fine m g z) D))
  conv at hb => lhs; rw [Turn.Draw.carry_price]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
