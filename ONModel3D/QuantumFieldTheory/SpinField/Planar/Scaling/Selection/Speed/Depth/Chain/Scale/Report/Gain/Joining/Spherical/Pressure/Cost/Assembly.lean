module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Pool
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Assembly

/-! A uniform real assembly for a first-stage cluster of occupied and scalar objects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Real (exp)

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) (hu : u ∈ source n b A ha)
    (y : Finset (Cell n))

def assembly :
    ContinuousMultilinearMap ℝ (fun _ : ↥u => Common E) (Common E) :=
  let : Nonempty ↥u := (mem_filter.mp hu).2.1.to_subtype
  assemble hn hb' hb (pieces_connected hu) hA hL S P y

theorem assembly_cost :
    ‖assembly hn hb' hb hA hL S P hu y‖ ≤ (1+‖S‖*‖P‖) *
      ((∏ i : u, M.tariff A b (regionOf i.val)) * 2^Fintype.card ↥u) := by
  let : Nonempty ↥u := (mem_filter.mp hu).2.1.to_subtype
  exact assemble_bound hn hb' hb (pieces_connected hu) hA hL S P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
