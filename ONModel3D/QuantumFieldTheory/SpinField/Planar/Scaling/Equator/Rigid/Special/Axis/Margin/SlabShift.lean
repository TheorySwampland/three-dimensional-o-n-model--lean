module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabField
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Stationary

/-! A stationary field translation pulls back a vacuum leg by translating its test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory Filter QFTInfra.Foundation NonGaussian
open Recovery.Plane (stationary)
open Recovery.Plane.Embedding (pull)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a : ℕ → Spacing} {z : Spacing → Spacing}

theorem fieldLeg_pull_move (hm : RepresentsMoments Q M) {x : Point 2}
    (h : MeasurePreserving (move x) Q.toMeasure Q.toMeasure) (G : RealTest) :
    pull h (fieldLeg hm G) = fieldLeg hm (G.compSubConstCLM ℝ x) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp (fieldLeg_apply hm G)).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (fieldLeg_apply hm (G.compSubConstCLM ℝ x)).symm
  funext ω
  change (ω ((componentTest 0 G).compSubConstCLM ℝ x) : ℂ) =
    (ω (componentTest 0 (G.compSubConstCLM ℝ x)) : ℂ)
  apply congrArg Complex.ofReal
  apply congrArg ω
  exact SchwartzMap.ext fun y => by simp only [SchwartzMap.compSubConstCLM_apply, componentTest_apply]

theorem fieldLeg_timeShift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hm : RepresentsMoments Q M) (G : RealTest) (s : ℝ) :
    pull (stationary hν hS ha hl (Pi.single 0 s)) (fieldLeg hm G) =
      fieldLeg hm (G.compSubConstCLM ℝ (Pi.single 0 s)) :=
  fieldLeg_pull_move hm (stationary hν hS ha hl (Pi.single 0 s)) G

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
