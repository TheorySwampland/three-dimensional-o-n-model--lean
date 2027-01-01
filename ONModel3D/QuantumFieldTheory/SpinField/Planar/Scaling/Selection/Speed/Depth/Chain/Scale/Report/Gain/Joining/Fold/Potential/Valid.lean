module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Symmetry

/-! The field component of each source is centered and has all the signed symmetries of the background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Pair Form extract)
open Actual.Jet (Field Law Graded point layers curve assemble assembled point_grade)
open Meet.Reading (positive Hilbert)
open Word.Arm (Sampling)
open scoped Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m s n d : ℕ} {κ : ℝ}
    {q : ℕ → Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    {Y V : X → Actual.Jet.Field q} {F D : X → Law A s}

open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects Symmetric)
open Actual.Update (Invariant)
open Actual.Jet (Valid symmetric_sum symmetric_scale)

theorem valid [Nonempty A] {β : Group3 →* Equiv.Perm A}
    (hK : Respects β K) (Y : Actual.Jet.Field q) (F : Law A s) (V : Actual.Jet.Field q) (D : Law A s)
    (j : ℕ) (hs : Symmetric β (q j))
    (hy : ∀ i < n, Invariant β (layers hκ hq Y i j))
    (hv : ∀ i < n, Invariant β (layers hκ hq V i j)) :
    Valid β (q (j+1)) (source hc hκ hq Y F V D n j).1 := by
  rw [source,Prod.fst_sum]
  refine Valid.sum fun d _ => ?_
  rw [term,extract,Prod.fst_sum]
  refine Valid.sum fun i _ => ?_
  rw [Prod.smul_fst]
  refine Valid.scale (forward_valid hc (positive (hq j) hκ) hK hs ?_ ?_ _ _) _
  · simp only [curve,Prod.fst_sum]
    refine symmetric_sum fun t _ => ?_
    rw [Prod.smul_fst]
    exact symmetric_scale (hy t.val t.isLt) _
  simp only [signal,Prod.fst_sum]
  refine symmetric_sum fun t _ => ?_
  rw [Prod.smul_fst]
  exact symmetric_scale (hv t.val t.isLt) _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
