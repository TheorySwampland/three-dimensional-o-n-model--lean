module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Result

/-! Telescope interpolated finite defects before removing the scalar part of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Power (extract weight center)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η e D c C : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k : ℕ} {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H V : Layers A}

def uncentered (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H V : Layers A) : Layers A :=
  extract (d+2) 1 (fun t => Update.Field.raw hc hq (d+1) (H+t • V)) -
    increment hc hq (d+1) H V

def gap (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (z : Letters A) (d : ℕ) (H V : Layers A) : Layers A :=
  extract (d+2) 1 (fun t => Update.Field.source hc hq z (d+1) (H+t • V)) -
    forward hc hq z (d+1) H V

theorem telescope : uncentered hc hq d H V =
    Update.Field.increment (fun N => defect hc hq N d H V) := by
  let T (t : ℝ) (N : ℕ) := Update.potential hc hq N (d+1) (H+t • V)
  let W (N : ℕ) := mixed hc hq N (d+1) H V
  have he : (fun N => defect hc hq N d H V) = extract (d+2) 1 T - W := by
    funext N
    simp only [defect,extract,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,T,W]
  rw [he,map_sub]
  simp only [uncentered,increment,Update.Field.raw,extract,map_sum,map_smul,T,W]

theorem centered : gap hc hq z d H V = zeroMean z (uncentered hc hq d H V) := by
  change extract (d+2) 1 (fun t => center z (Update.Field.raw hc hq (d+1) (H+t • V))) -
    center z (increment hc hq (d+1) H V) = center z (uncentered hc hq d H V)
  simp only [uncentered,extract,map_sub,map_sum,map_smul]

theorem residual (hk : 1 ≤ k) (hc' : 0 < c)
    (hu : Decays z (2*k) c C (uncentered hc hq d H V)) :
    ∃ a : ℝ, ∀ N, NormLE z (2*k) (C*exp (-(c*((N+1:ℕ):ℝ))))
      (summed z (gap hc hq z d H V) + a • (Hilbert.tests z).one -
        (Hilbert.tests z).expand (box N) (defect hc hq N d H V)) := by
  rw [centered,telescope]
  rw [telescope] at hu
  exact Update.Field.increment_tail hk hc' hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
