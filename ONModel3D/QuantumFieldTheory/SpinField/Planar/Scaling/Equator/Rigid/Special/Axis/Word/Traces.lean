module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Color
import Mathlib.Tactic.Positivity

/-! One family of traces is used for both the spectral external leg
and the bounded approximations of the higher magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open Recovery.Plane (space)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Transfer (chartSmooth chartCompact)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

structure Traces (hm : RepresentsMoments Q M) where
  vector : Fin 2 → ℕ → Plane → space Q
  read : Fin 2 → ℕ → Plane → Field 2 → ℝ
  measurable : ∀ i n y, Measurable[zeroRecord] (read i n y)
  real : ∀ i n y, ⇑(vector i n y).val =ᵐ[Q.toMeasure] fun w => (read i n y w : ℂ)
  limit : ∀ i n y, Tendsto (fun m => Color.fieldLeg hm i
    (slabTest m (chartSmooth n y) (chartCompact n y))) atTop (𝓝 (vector i n y).val)

theorem traces {ν : State} {S : LatticeFamily} {p : RealTest} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q)) : Nonempty (Traces hm) := by
  obtain ⟨a,ha,hl⟩ := hQ
  choose Y X hX hx hY using fun (i : Fin 2) n y => Color.slab_trace hν hS ha hl hp
    (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩) hm hq h₂ hy hd i
    (chartSmooth n y) (chartCompact n y)
  exact ⟨⟨Y,X,hX,hx,hY⟩⟩

namespace Traces

variable (T : Traces hm)

theorem reference (n : ℕ) (y : Plane) : Tendsto
    (fun m => fieldLeg hm (slabTest m (chartSmooth n y) (chartCompact n y)))
    atTop (𝓝 (T.vector 0 n y).val) := by
  refine (T.limit 0 n y).congr fun m => ?_
  exact Lp.ext ((Color.fieldLeg_apply hm 0 _).trans (fieldLeg_apply hm _).symm)

def observation (b : Letter) {c : ℝ} (hc : 0 < c) : Sequence.Reading Q zeroRecord :=
  trim Q (T.measurable b.color b.level b.point.2) hc

def op (b : Letter) {c : ℝ} (hc : 0 < c) : space Q →L[ℂ] space Q :=
  (T.observation b hc).multiplier

theorem op_norm (b : Letter) {c : ℝ} (hc : 0 < c) : ‖T.op b hc‖ ≤ c :=
  trim_norm Q _ hc

theorem op_self (b : Letter) {c : ℝ} (hc : 0 < c) : IsSelfAdjoint (T.op b hc) := by
  rw [IsSelfAdjoint,ContinuousLinearMap.star_eq_adjoint,op,Sequence.Reading.multiplier_adjoint]

end Traces

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
