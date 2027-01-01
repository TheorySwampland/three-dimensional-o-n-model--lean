module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.OrbitPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Panel

/-! Use the actual averaging of the front labels of the spherical panel to obtain price symmetry on its fixed sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open QFTInfra.Foundation (Point)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box point point_linear digit bits)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Menu (node rounded picked)
open Selection.Network.Flow.Slot (scale)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {m j : ℕ} {r s : ℝ} {x : Point 2}

open Matrix
open Selection.Network.Eliminate (low Label averaged)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector)
open Mark.Group.Band (covariant_front)
open Carrier.Spin (carryWord)
open Acceleration.Menu (fold Signal)

variable [Fintype κ] {ι : Type} [Fintype ι] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (sp : Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    (u : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal p₀))
    {book : Mark.Book κ} {c : κ → Label book.lo book.hi →₀ ℝ}
    (he : F.ends = book.ends) (hc : book.left = averaged sp.system sp.orthogonal e c)
local notation "S" => Mark.Group.coeff ℝ (Grade.Fixed.spread sp e u)
include he hc

theorem spread (v : ι → ℝ) : Fixed F (S *ᵥ v) := by
  intro g
  have h := (covariant_front sp e ℝ hc).column u g v
  rw [show book.front ℝ Frame.unit = Mark.column F ℝ from
    funext (Mark.Book.front_unit (J := ℝ) he)] at h
  exact h

theorem spread_price {A : Type} [Fintype A] {γ σ : ℝ}
    {q : Signal A F γ Δ σ} {β : Group3 →* Equiv.Perm A} (ht : Natural q β)
    (hr : ClearAt F r) (g : Group3) (v : ι → ℝ) (w : Word A m) (n b k : ℕ) :
    fold F (fun z => q.weight r m j n b k (F.ends.inner z) (carryWord β g m w)) (S *ᵥ v) =
      fold F (fun z => q.weight r m j n b k (F.ends.inner z) w) (S *ᵥ v) :=
  rotated ht g hr (spread sp e u he hc v) w

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
