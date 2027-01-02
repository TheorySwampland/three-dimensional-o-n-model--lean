module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed
import Mathlib.Analysis.Analytic.Constructions

/-! Read a bridge and the pairing at the signed times specified by the
individual words. The coefficients of the dual come from the inverse
of the assembled pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}

def words (o : F.Tables) (u : Wide) (l : ℕ) (θ : X → ℤ → Table.Map F.Tone)
    (x : X) (w : Flow.Family) : PowerSeries ℝ :=
  jet (fun z => byPeriod o u l (θ z) w) x

theorem read_analytic (o : F.Tables) (u : Wide) (l : ℕ) {θ : X → ℤ → Table.Map F.Tone}
    (hθ : ∀ t, AnalyticAt ℝ (fun z => θ z t) 0) (w : Flow.Family) :
    AnalyticAt ℝ (fun z => byPeriod o u l (θ z) w) 0 :=
  (word_analytic o u w _).comp (hθ (Flow.period F.ratio.val F.period w -
    (((l+1)*F.long : ℕ) : ℤ)))

theorem read_matrix (o : F.Tables) (u : Wide) (l : ℕ) {θ : X → ℤ → Table.Map F.Tone}
    (hθ : ∀ t, AnalyticAt ℝ (fun z => θ z t) 0) (x : X) (n : ℕ) (i j : κ) :
    jet (fun z => bridgeMatrix F (byPeriod o u l (θ z)) n i j) x =
      bridgeMatrix F (words o u l θ x) n i j := by
  let a := fun b : Fin F.ends.count × Fin F.ends.count =>
    F.ends.left i b.1 * F.ends.right j b.2
  let f := fun (b : Fin F.ends.count × Fin F.ends.count) (z : X) =>
    byPeriod o u l (θ z) (F.bridge b.1 b.2 n)
  have hf (b) : AnalyticAt ℝ (f b) 0 := read_analytic o u l hθ _
  change jet (fun z => ∑ b, a b * f b z) x = ∑ b, a b • jet (f b) x
  rw [jet_sum (F := fun b z => a b * f b z) (fun b => analyticAt_const.mul (hf b))]
  exact sum_congr rfl fun b _ => jet_scale _ (hf b) x

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)

def inverse (u : Wide) (l : ℕ) (θ : X → ℤ → Table.Map F.Tone) (x : X) :
    Matrix κ κ (PowerSeries ℝ) :=
  Matrix.of fun i j => jet (fun z => B.twin.form (byPeriod o u l (θ z)) (i,j)) x

theorem timed_inverse (u : Wide) (hp : F.Paid N F.bound)
    (θ : X → ℤ → Table.Map F.Tone) (l : ℕ) (x : X) :
    capture (fun z => (rawGram F (byPeriod o u l (θ z)))⁻¹ʳ) x = inverse B u l θ x := by
  ext i j : 1
  exact congrArg (fun f => jet f x) (funext fun z => (gram_form B u hp l (θ z) i j).symm)

theorem timed_gram (o : F.Tables) (u : Wide) (θ : X → ℤ → Table.Map F.Tone) (l : ℕ)
    (hθ : ∀ t, AnalyticAt ℝ (fun z => θ z t) 0) (x : X) :
    capture (fun z => rawGram F (byPeriod o u l (θ z))) x =
      bridgeMatrix F (words o u l θ x) 0 := by
  ext i j : 1
  simp only [capture,Matrix.of_apply,raw_entry]
  exact read_matrix o u l hθ x 0 i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
