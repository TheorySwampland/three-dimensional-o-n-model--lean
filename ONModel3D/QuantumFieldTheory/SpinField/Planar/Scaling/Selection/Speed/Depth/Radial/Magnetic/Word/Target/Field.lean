module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Gibbs

/-! The exact lattice point observable supported on a survey cube. -/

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

def point (r : Spacing) (y : Site) (c : Fin 2) : Observable :=
  fun σ => (axialUnit hν r).val * (σ y).val c

theorem continuous_point (r : Spacing) (y : Site) (c : Fin 2) :
    Continuous (point hν r y c) := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ y).val) :=
    (continuous_apply y).subtypeVal
  exact continuous_const.mul ((EuclideanSpace.proj c).continuous.comp hc)

def sample (b : Book κ) (R : Spacing) (T : ℝ) (B L j : ℕ) (w : Words t)
    (i : Index (marks b t j w)) :=
  point hν (Short.mesh R b.unit T B (scene t) (atom w i))
    (offset R T B (scene t) (atom w i) L ((marks b t j w).get i).1)
    (Magnetic.Word.Geometry.color (scene t) (atom w i))

theorem supported (hh : 40 ≤ H) (hw : Ready ε t j w)
    (hB : F.ratio.val = (B:ℝ))
    (ha : (spacing T).val * width L = (Signal.step F j).val)
    (hr : ∀ u ∈ w, Accurate R T δ B (scene t) u)
    (he : δ * F.period ≤ (Signal.step F j).val) (hd : 0 ≤ δ) :
    Cube.Supported (fun i => span m g H ((marks b t j w).get i) L)
      (sample hν b R T B L j w) := by
  intro i
  refine ⟨continuous_point hν _ _ _,?_⟩
  have hl := (hw.units _ (atom_mem i)).2
  have hl' : unit B (scene t) (atom w i) ≤ F.period := by rw [← hB]; exact hl
  have hc := offset_bound ha (hr _ (atom_mem i)) ((mul_le_mul_of_nonneg_left hl' hd).trans he)
  have hs := at_index hw i
  have hs' : ((marks b t j w).get i).1 = Collision.cell (Signal.step F j)
      (Signal.place B (scene t) (atom w i)) := by rw [← hB,hs]
  have hp : offset R T B (scene t) (atom w i) L ((marks b t j w).get i).1 ∈
      box (span m g H ((marks b t j w).get i) L) := by
    rw [hs']
    apply mem_box_norm.mpr
    exact hc.trans (by exact_mod_cast span_lower m g hh _ L)
  intro σ η heq
  unfold sample point
  rw [heq _ hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
