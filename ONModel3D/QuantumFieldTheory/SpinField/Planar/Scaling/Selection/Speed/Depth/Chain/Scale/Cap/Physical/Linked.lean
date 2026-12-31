module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Linked

/-! Read all outer words of the long template with one short
template on the same coefficient algebra and at one width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label realize)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Network.Flow (Response Wide)
open Flow.Slot (table)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b l j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d d' : κ → Outside →₀ ℝ}
    (f : Template s e u y R A l 1 c d) (g : Template s e u y R A b j c d')
    {w v : Wide} {q : ℝ} (hq : 1/3 ≤ q) (hu : q < 1/2) (hw : w.val ≤ 1/10)

open Flow.Mark (gram moment Dilates Linked Book panel view)
open Flow.Joint.Change (remote)

variable {J : Type} [CommRing J] [Algebra ℝ J]
    {L : Flow.Mark.Space J →ₗ[J] J} {B : Module.End J (κ → J)}
    {t : J} {Y : Flow.Family → J}

include hu hw in
theorem Template.linked {d₀ : ℕ} (hp : b = l^d₀) (hd : ∀ z, gram f.frame L (B z) = z)
    (hc : Dilates (moment L) f.frame.ratio t) (ht : f.book.Printed L B f.frame Y)
    (i : Fin g.frame.ends.count) :
    let O := g.frame.topWord i Flow.Frame.unit.2
    Flow.Mark.Linked L (f.placement q hq) (panel f.frame L B hd) Y
      (f.book.localState L B f.frame q) O (view L O) := by
  intro O
  have h := f.room hq hu hw
  have he : g.frame.period = f.frame.period^d₀ := by
    rw [f.period,g.period,hp,Nat.cast_pow]
  have hO := remote g.result.valid.fit (g.placement q hq) (f.protect.trans g.protect.symm) he i
  exact Book.link f.book_ends hd hc h (f.placement q hq) ht hO
    (f.book.socket_plain L B h.fit hO (g.frame.topWord_plain i _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
