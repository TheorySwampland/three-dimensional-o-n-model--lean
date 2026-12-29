module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Limit.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Limit.Vitali
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Traces

/-! Thin future slabs converge in the fourth norm to the actual translated time-zero trace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Probe (Traces)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}

theorem independentSlab_fourth_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {hm : RepresentsMoments Q M} (T : Traces hm)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0 : ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    (i : Fin 2) (k : ℕ) (t : ℝ) (y : Plane) :
    let X (ω : Field 2) := T.read i k y (move (Pi.single 0 t) ω)
    (∀ n, MemLp (slabObservation i n k t y) 4 Q.toMeasure) ∧ MemLp X 8 Q.toMeasure ∧
      Tendsto (fun n => eLpNorm (slabObservation i n k t y - X) 4 Q.toMeasure) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨C,hC,hb⟩ := independentSlab_eighth_bound hν hS ha hl hp hQ hm hq h₂ hy hd i k
  have hmeas := Margin.PlaneWord.placed_inMeasure hν hS ha hl hm i t
    (T.limit i k y) (T.real i k y)
  exact ⟨fun n => (hb n t y).1.mono_exponent (by norm_num),
    fourth_limit_of_eighth_bound hC (fun n => (hb n t y).1.aestronglyMeasurable)
      (fun n => (hb n t y).2) hmeas⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
