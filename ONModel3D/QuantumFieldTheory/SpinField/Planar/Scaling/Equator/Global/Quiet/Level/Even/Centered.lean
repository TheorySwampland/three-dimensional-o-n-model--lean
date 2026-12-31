module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Reflected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Center
import Mathlib.Tactic.Positivity

/-! The centered vector has norm bounded by a constant times the two-point reflection form. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical MeasureTheory NonGaussian
open Recovery.Plane (future vacuum mirror_preserving project)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {c Δ B : ℝ}

theorem centered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Lp ℝ 2 Q.toMeasure}, Positive hu X → ‖X‖ ≤ B →
      AEStronglyMeasurable[info future] (⇑X) Q.toMeasure →
      ∀ (hplus : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure)
        (hminus : MemLp (fun w => Real.exp (-X w)) 2 Q.toMeasure),
      ‖((2:ℂ)⁻¹) • (expVector hplus + expVector hminus) -
        ((∫ w, Real.cosh (X w) ∂Q.toMeasure : ℝ):ℂ) • vacuum Q‖ ≤
        C * (∫ w, X w * X (zeroMirror w) ∂Q.toMeasure) := by
  obtain ⟨C,hC,h⟩ := cosh hν hS hp hQ hu hr hB
  refine ⟨Real.sqrt C,by positivity,fun {X} hx hb hm hplus hminus => ?_⟩
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hQ).2
  obtain ⟨a,ha,hl⟩ := hQ
  let hj := mirror_preserving hν hS hl
  let Y := Lp.compMeasurePreserving _ hj X
  have hy : ⇑Y =ᵐ[Q.toMeasure] fun w => X (zeroMirror w) :=
    Lp.coeFn_compMeasurePreserving X hj
  have he : (∫ w, X w * Y w ∂Q.toMeasure) = ∫ w, X w * X (zeroMirror w) ∂Q.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hy] with w hw
    rw [hw]
  have hzero : 0 ≤ ∫ w, X w * X (zeroMirror w) ∂Q.toMeasure := by
    have hsq := project_sq hν hS ha hl hn (Lp.memLp X) hm
    rw [show (fun w => X w * X (zeroMirror w)) = (fun w => X (zeroMirror w) * X w)
      from funext fun _ => mul_comm _ _,← hsq]
    exact sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hzero)
  rw [Refined.Quarter.centered_sq hν hS ha hl hn hplus hminus hm hy rfl,
    mul_pow,Real.sq_sqrt hC.le,← he]
  exact h X Y hx (hx.mirror hj) hb ((Lp.compMeasurePreservingₗᵢ ℝ _ hj).norm_map X |>.trans_le hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
