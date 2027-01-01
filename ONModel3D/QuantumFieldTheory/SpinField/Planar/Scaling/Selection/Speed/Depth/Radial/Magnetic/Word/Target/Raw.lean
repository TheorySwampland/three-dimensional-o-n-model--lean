module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Program

/-! Translation invariance gives exactly the physical word from the genuinely shifted points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Network Network.Diagram Cut
open Magnetic.Word.Geometry (site unit loc scene Accurate Fine Allowed Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Stress (position)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {B L j : ℕ} {R τ : Spacing} {T A δ : ℝ} {X : Data s}
    {κ : Type} {F : Flow.Frame κ} {u : Atom s}

open Network.Flow.Mark (Book)
open Contact (Words marks)
open Survey (Index span)
open Real
variable {b : Book κ} {t : F.Tone} {w : Words t} {ε : ℝ}

open MeasureTheory NonGaussian Stress.Fixed
open Equator.Rigid (axialUnit)
open StatisticalMechanics (shift)
open scoped Topology
variable {ν : Collision.State} (hν : IsFreeBoundaryState betaChi ν)
    {m g H : ℕ}

open Meet.Marker (word)

theorem raw (b : Book κ) (R : Spacing) (T : ℝ) (B L j : ℕ) (w : Words t) :
    (∫ σ, Meet.Marker.word Finset.univ (Cube.shifted
      (fun i => center 0 L ((marks b t j w).get i).1)
      (sample hν b R T B L j w)) σ ∂ν.toMeasure) =
      Short.raw hν b.unit R T B (scene t) w := by
  let f := fun σ => (w.map (fun i => Short.field hν R b.unit T B (scene t) i σ)).prod
  have he (σ : SpinConfiguration 2) :
      Meet.Marker.word Finset.univ (Cube.shifted (fun i => center 0 L ((marks b t j w).get i).1)
        (sample hν b R T B L j w)) σ = f (StatisticalMechanics.shift (-origin T B (scene t)) σ) := by
    unfold f Meet.Marker.word
    rw [← product b j w]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Short.field_apply]
    simp only [Cube.shifted,sample,point,StatisticalMechanics.shift,offset]
    rw [show ∀ x y z : Site, x+(y-z-x) = -z+y from fun _ _ _ => by abel]
  have hf : Continuous f := by
    have hprod : f = fun σ => ∏ i : Index (marks b t j w),
        Short.field hν R b.unit T B (scene t) (atom w i) σ :=
      funext fun σ => (product b j w (fun i => Short.field hν R b.unit T B (scene t) i σ)).symm
    rw [hprod]
    refine continuous_finsetProd _ fun i _ => ?_
    rw [show Short.field hν R b.unit T B (scene t) (atom w i) =
      point hν (Short.mesh R b.unit T B (scene t) (atom w i))
        (site R T B (scene t) (atom w i)) (Magnetic.Word.Geometry.color (scene t) (atom w i)) from
      funext (fun σ => Short.field_apply hν R b.unit T B (scene t) (atom w i) σ)]
    exact continuous_point hν _ _ _
  simp_rw [he]
  rw [← StatisticalMechanics.integral_translate _ ν hf,
    (StatisticalMechanics.translationInvariant_iff ν).mp (Threshold.state_of_free hν).stationary]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
