module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Output

/-! Pair the two halves by the bounded inclusions. The drift multiplier and all Taylor estimates remain in the product sequence space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X E Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X V} {a b : Family ℕ X E}
    {A B : Family ℕ X (Y →L[ℝ] E)} {R : Family ℕ X Y}
    {f g : V → Y →L[ℝ] E}

def pair (a b : Family ℕ X E) : Family ℕ X (E × E) :=
  Move.read (ContinuousLinearMap.inl ℝ E E) a + Move.read (ContinuousLinearMap.inr ℝ E E) b

theorem pair_apply (a b : Family ℕ X E) (s n : ℕ) (x : Fin n → X) :
    pair a b s n x = (a s n x,b s n x) := by
  change (a s n x,(0:E)) + (0,b s n x) = _
  exact Prod.ext (add_zero _) (zero_add _)

theorem pair_bound (ha : BoundedCoeff l a) (hb : BoundedCoeff l b) :
    BoundedCoeff l (pair a b) :=
  bounded_add (bounded_linear _ ha) (bounded_linear _ hb)

def joined (A B : Family ℕ X (Y →L[ℝ] E)) : Family ℕ X (Y →L[ℝ] (E × E)) :=
  (fixed X (ContinuousLinearMap.inl ℝ E E) ⋄ A) +
    (fixed X (ContinuousLinearMap.inr ℝ E E) ⋄ B)

theorem joined_eval (hA : Evaluates l w p f A) (hB : Evaluates l w p g B)
    (hw : Tendsto w l (𝓝 0)) :
    Evaluates l w p (fun z => (f z).prod (g z)) (joined A B) := by
  have h := ((Evaluates.constant (ContinuousLinearMap.inl ℝ E E)).compose hA hw).add
    ((Evaluates.constant (ContinuousLinearMap.inr ℝ E E)).compose hB hw)
  have he : (fun z => (ContinuousLinearMap.inl ℝ E E).comp (f z) +
      (ContinuousLinearMap.inr ℝ E E).comp (g z)) = (fun z => (f z).prod (g z)) := by
    funext z
    refine ContinuousLinearMap.ext fun y => ?_
    exact Prod.ext (add_zero _) (zero_add _)
  rw [he] at h
  exact h

private theorem mapped {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (j : E →L[ℝ] T) (hw : PositiveScale l w)
    (h : Modulo l w v a (Series.apply A R)) :
    Modulo l w v (Move.read j a) (Series.apply (fixed X j ⋄ A) R) :=
  (Move.read_modulo j hw h).trans (((chain_apply _ _ _).trans (fixed_action j _)).symm.modulo v)

theorem pair_modulo (hw : PositiveScale l w)
    (ha : Modulo l w v a (Series.apply A R)) (hb : Modulo l w v b (Series.apply B R)) :
    Modulo l w v (pair a b) (Series.apply (joined A B) R) :=
  ((mapped (ContinuousLinearMap.inl ℝ E E) hw ha).add
    (mapped (ContinuousLinearMap.inr ℝ E E) hw hb)).trans ((apply_add _ _ _).modulo v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
