module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Sign

/-! The reflected parent uses the same measured transition as the
original parent. This gives the two independent symmetries on all inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    {X : Supply κ Q Δ p d u η}
    (h : Patch.Link M K τ s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    {v : Table.Map X.F.Tone}

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {θ : Wide} {t : Grade.Sample l book θ C A Δ}
    (r : Record X t v)

open Mark (negative)
open Mark.Orbit (push)
open Registration.Arm (Anchor)
open Network.Eliminate (Label averaged)
open scoped Ring

variable {p₀ : ℝ} (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {c : κ → Label book.lo book.hi →₀ ℝ} {c' : κ → Mobius.Table.Outside →₀ ℝ}
    (hc : book.left = averaged sp.system sp.orthogonal e c)
    (hr : book.right = averaged sp.system sp.orthogonal e c')
    (hs : Mark.Similar t.L) (hi : Mark.Orbit.Invariant book ℝ) (hk : Mark.Keeps t.L negative)
    (hd : ∀ w, (X.gram v)⁻¹ʳ w = t.D w)
    (hq : ∀ i, (q i).read = fun g => g.value (Anchor.cell i).pole book t.L t.D F)
    (x : Cell (n*b))

variable {S : low Q Δ p →L[ℝ] Mass X.F u} {P : Finset (Cell (n*b)) → N Graph →L[ℝ] low Q Δ p}
    {P' : Finset (Cell n) → N Graph →L[ℝ] low Q Δ p} (hP : Natural S P) (hP' : Natural S P')
    (y : Carrier.Common (Mass X.F u))

include hP hP'

theorem point_mirror (δ : ℝ) :
    point X h q v δ S P P' x.mirror (Reflected.change Reflected.action y) =
      Reflected.change Reflected.action (point X h q v δ S P P' x y) := by
  rw [point_apply,point_apply,Orientation.parent_mirror,Orientation.choose_mirror,
    hP.toFace_mirror,hP'.fromFace_mirror]

include r hc hr hs hi hk hd hq in
theorem point_spin :
    point X h q v t.δ S P P' x (spin y) = spin (point X h q v t.δ S P P' x y) := by
  rw [point_apply,point_apply,hP.toFace_spin,step_sign h q r sp e hc hr hs hi hk hd hq,
    hP'.fromFace_spin]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
