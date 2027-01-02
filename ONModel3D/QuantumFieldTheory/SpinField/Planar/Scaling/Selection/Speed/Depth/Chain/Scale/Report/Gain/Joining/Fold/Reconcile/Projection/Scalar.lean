module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Equation

/-! A change of argument acts on both readings of a rotated pair through
the same scalar functional. Diagonal recovery controls the composition
even when the original formal multilinear series is not symmetric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Meet Network
open WordJet PowerSeries
open Selection.Path Selection.Path.Series
open Lag.Panel (compositionPrice composition_nonneg)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {k L : ℕ} {A E : ℝ}

def Control (F : Flow.Frame κ) (k L : ℕ) (A E : ℝ)
    (p : FormalMultilinearSeries ℝ X (Table.Map F.Tone)) : Prop :=
  ∀ i ≤ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ t : F.Tone,
    |p i (fun _ => x) t| ≤ A ∧
      ∀ a : Group3, t.val.val.1 ≤ L → |deviation a t (p i (fun _ => x))| ≤ E

theorem scalar (T : FormalMultilinearSeries ℝ X X) (ht : T 0 = 0)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Y →L[ℝ] ℝ) (p : FormalMultilinearSeries ℝ X Y)
    {i : ℕ} (hE : 0 ≤ E)
    (h : ∀ j ≤ i, ∀ z, ‖z‖ ≤ 1 → |U (p j (fun _ => z))| ≤ E)
    {x : X} (hx : ‖x‖ ≤ 1) :
    |U (p.comp T i (fun _ => x))| ≤ compositionPrice T i * E := by
  have h' : ∀ j ≤ i, ∀ z : X, ‖z‖ ≤ 1 →
      |coeff j (Profile.ray (U.compFormalMultilinearSeries p) z)| ≤ E := by
    intro j hj z hz
    rw [Profile.ray,coeff_mk,ContinuousLinearMap.compFormalMultilinearSeries_apply']
    exact h j hj z hz
  have hu := Lag.Panel.replace_bound T hE h' hx
  rw [Lag.replace_ray ht,Selection.Path.Series.linear_comp,Profile.ray,coeff_mk,
    ContinuousLinearMap.compFormalMultilinearSeries_apply'] at hu
  exact hu

theorem Control.compose {p : FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    (h : Control F k L A E p) (hA : 0 ≤ A) (hE : 0 ≤ E)
    {T : FormalMultilinearSeries ℝ X X} (ht : T 0 = 0) {B : ℝ}
    (hb : ∀ i ≤ k, compositionPrice T i ≤ B) :
    Control F k L (B*A) (B*E) (p.comp T) := by
  intro i hi x hx t
  constructor
  · exact (scalar T ht (Table.eval t) p hA (fun j hj y hy =>
      (h j (hj.trans hi) y hy t).1) hx).trans (mul_le_mul_of_nonneg_right (hb i hi) hA)
  intro a ha
  exact (scalar T ht (deviation a t) p hE (fun j hj y hy =>
    (h j (hj.trans hi) y hy t).2 a ha) hx).trans (mul_le_mul_of_nonneg_right (hb i hi) hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
