module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Measure

/-! On each parent support the output projection is fixed before any label is measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Translation.Vacuum Finset
open Spherical.Projection (Canvas)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Network.Flow (Frame)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Acceleration.Scalar
open scoped Classical

variable {κ I J E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {k : ℕ} {b p H : ℝ}

structure Display (M : Model F) (E U I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (k : ℕ) (b p H : ℝ) where
  z : I → Atlas.Space
  scale : ℝ
  S : U →L[ℝ] E
  P : Finset I → N Graph →L[ℝ] U
  base : 1 ≤ b
  power : 0 ≤ p
  bound : ∀ y, 1+‖S‖*‖P y‖ ≤ H

namespace Display

variable (m : Display M E U I k b p H) (site : J → Finset I) (t : Finset J)

def part := selected M m.z m.scale m.S (m.P (t.biUnion site)) k site t
  m.base m.power (m.bound _)

theorem fee : ‖m.part site t‖ ≤ Real.exp (4*(k:ℝ)*((∑ j ∈ t, (site j).card : ℕ):ℝ)) :=
  selected_bound M m.z m.scale m.S (m.P _) k site t m.base m.power (m.bound _)

def costed (ht : t.Nonempty) (x : ↥t → Common E) :=
  Spherical.Projection.Price.weight b p (4*k) (t.biUnion site).card •
    gather M m.z m.scale m.S (m.P (t.biUnion site)) t site ht x

theorem real (ht : t.Nonempty) (x : ↥t → Common E) :
    m.part site t (fun j => embed _ (extra b p H • x j)) =
      embed _ (m.costed site t ht x) :=
  selected_scaled M m.z m.scale m.S (m.P _) k site t m.base m.power (m.bound _) ht x

end Display

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
