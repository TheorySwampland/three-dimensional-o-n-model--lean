module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Below

/-! Decoding the singleton restores its parent weight, with no residual normalization factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)
variable {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace Terms
variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable {i : Finset (Cell (n*b))}

def operator (w : Stage M E U n b ha c D B)
    (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (i : Finset (Cell (n*b))) :=
  Spherical.Projection.Price.weight b p (4*k) (w.target {.inl i}).card •
    (w.aloneOp i).comp (centered m i)

theorem single_value (hi : i ∈ active (n*b) A ha) (v : Body (n*b) ha (Common E)) :
    (q.encoded x y m he).value (q.menu x y).decoder {.inl i} v =
      embed _ (operator w m i (Record.coordinate i v)) := by
  let j : Cluster (n*b) := {.inl i}
  change (q.menu x y).combine (w.target j) ((q.menu x y).key j
    ((q.encoded x y m he).run j ((canvas (n*b) ha).extend (fun _ => Common E) v))) = _
  have h₀ := q.direct_read x y m he hi v
  rw [q.direct_value x y m he hi v] at h₀
  rw [h₀]
  exact q.display.decode_one (s := q.invoice x y) (g := x.layer) (h := y.layer)
    rfl (fun _ => rfl) (AlgEquiv.refl : MvPolynomial (Letters (n*b) (Common E)) ℂ ≃ₐ[ℂ] _)
    Function.Embedding.inr rfl (lower n ha _) j (w.aloneOp i (centered m i (Record.coordinate i v)))

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
