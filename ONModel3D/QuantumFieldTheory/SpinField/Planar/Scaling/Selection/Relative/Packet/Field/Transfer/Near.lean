module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Paired

/-! A strict magnetic tolerance in the limiting field gives the same
eventual tolerance in the original boxes. The marker and the reference
are evaluated on one common angular sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart (Tight Regular boxUnit box_factor)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry
open QFTInfra.Foundation UniqueCFT.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {A : Type} [Fintype A] {P Q : Reader A}

variable {P : Reader (A × Tag.Bits)} {l : Filter ℕ} {ψ : RealTest} {e : Tag.Gain}
    {freq δ : ℝ}

theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh k)) μ)
    (hψ : Stair.Interior ψ) (hP : Windowed P)
    (hn : (∫ ω, |(P.law ω).mean (Tag.mark 0) - e.val *
      Real.sin (freq * ω (componentTest 0 ψ))| ∂μ.toMeasure) < δ) :
    Sphere.Wall.Near ν id l ψ e.val freq δ
      (fun L => Tag.average (Meet.Restart.sensor hP.tight hS (boxUnit hν) L)) := by
  let F (ω : Field 2) := |(P.law ω).mean (Tag.mark 0) -
    e.val * Real.sin (freq * ω (componentTest 0 ψ))|
  have hf : Continuous F :=
    (show Continuous (fun ω => (P.law ω).mean (Tag.mark 0)) from
      continuous_finsetSum _ fun a _ => (hP.regular a).mul continuous_const).sub
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_eval_const (componentTest 0 ψ))))) |>.abs
  have hb (ω : Field 2) : ‖F ω‖ ≤ 2 := by
    rw [Real.norm_eq_abs,show |F ω| = F ω from abs_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans ?_
    have hh := (P.law ω).abs_mean_bound (f := Tag.mark 0) fun a => (Tag.abs_mark ..).le
    exact (add_le_add hh (e.signal_le _)).trans (by linarith only [e.lt])
  let G := BoundedContinuousFunction.ofNormedAddCommGroup F hf 2 hb
  have hv := Sphere.Wall.sampled (D := id) hν hS hl.1 G
  filter_upwards [hv.eventually_le_const hn] with L hL
  simp only [Tag.average,Meet.Restart.sensor,box_factor,origin,id_eq,
    Sphere.Wall.reference_sample ν hS hψ,Sphere.magnetic_apply]
  exact hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer
