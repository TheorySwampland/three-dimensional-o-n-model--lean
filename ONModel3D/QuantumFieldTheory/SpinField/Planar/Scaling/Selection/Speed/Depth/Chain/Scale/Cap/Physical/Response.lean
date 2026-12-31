module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detector

/-! Joint response for the two calibrated templates. The probe,
the period increment and the transition use the same upper slice,
so the lower slice requires just one loss of width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label realize)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Network.Flow (Response Wide)
open Flow.Slot (table)
open Flow.Joint (probe increment base field cost_nonneg measurable_cost)
open Flow.Joint.Change (transition transition_analytic transition_base)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b l j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d d' : κ → Outside →₀ ℝ}
    (f : Template s e u y R A l 1 c d) (g : Template s e u y R A b j c d')
    {w v : Wide} {q : ℝ} (hq : 1/3 ≤ q) (hu : q < 1/2) (hw : w.val ≤ 1/10)

set_option maxHeartbeats 1600000 in
theorem Template.response [Nonempty κ]
    (hd : Flow.Invariant.Intertwines s (realize e d Q Δ)) :
    let C := transition f.result g.result (f.room hq hu hw) (f.placement q hq)
    let o := base f.frame g.frame (table f.result) (table g.result)
    C (o w.val) = 1 ∧
    ∃ (ρ K : ℝ) (B : Network.Flow.Response (Fin r → ℝ) (Flow.Joint.cost f.frame g.frame)
        (cost_nonneg f.frame g.frame) (measurable_cost f.frame g.frame) o 0 w.val ρ K),
      0 ≤ K ∧ B.map = field f.result.solution g.result.solution w C := by
  intro C o
  have he := f.protect.trans g.protect.symm
  exact ⟨transition_base _ _ _ _ he hd,
    Flow.Joint.exists_response _ _ w C (transition_analytic _ _ _ _)⟩

set_option maxHeartbeats 600000 in
theorem Template.detector [Nonempty κ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {D : Table.Map f.frame.Tone → E} {J : (Fin r → ℝ) ≃L[ℝ] E}
    (hv : v.val = w.val*(1/2)) (hvw : v.val < w.val)
    (hD : AnalyticAt ℝ D (f.frame.slice (table f.result) w.width))
    (hJ : (fderiv ℝ D (f.frame.slice (table f.result) w.width)).comp
      (f.result.solution.flow v.val w.val (f.frame.slice (table f.result) v.width)) =
        J.toContinuousLinearMap) (n : ℕ) :
    let P := Flow.Joint.probe g.frame f.result.solution v w D
    let N := increment g.frame f.result.solution v w n
    let z := base f.frame g.frame (table f.result) (table g.result) (w.val*(1/2))
    AnalyticAt ℝ P z ∧ P z = J.toContinuousLinearMap ∧ AnalyticAt ℝ N z := by
  intro P N z
  unfold z
  rw [← hv]
  refine ⟨Flow.Joint.probe_analytic _ _ _ hvw hD,?_,
    Flow.Joint.increment_analytic _ _ _ _ hvw.le⟩
  unfold P
  rw [Flow.Joint.probe_base _ _ _ hvw.le]
  exact hJ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
