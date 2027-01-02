module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price

/-! Bound the derivative of each signed displacement before multiplying it by the shifted column. At time zero it is the constant identity operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move Lag
open Lag.Ordinary (Light Encodes)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X}


def slope (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (up : Bool) :=
  lagCut w J (fun i s => (Ordinary.argument R s (time up i)).derivSeries)

theorem slope_bound (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (up : Bool) :
    Stacked l (slope w J R up) := by
  refine Stacked.of_light ?_ (lagCut_finite _ _ _)
  intro ε hε n
  obtain ⟨M,hM,h⟩ := Panel.growth_derivative (Ordinary.argument_growth hR) n ε hε
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with s hs i
  by_cases hi : (i:ℝ) ≤ Meet.Weight.threshold w J s
  · simpa only [slope,lagCut,ite_eq_left hi,Meet.Green.discount,time_abs] using hs (time up i)
  rw [slope,lagCut,ite_eq_right hi,FormalMultilinearSeries.zero_apply,norm_zero]
  exact mul_nonneg hM (Real.exp_pos _).le

theorem identity_derivative :
    (FormalMultilinearSeries.id ℝ X 0).derivSeries =
      constFormalMultilinearSeries ℝ X (ContinuousLinearMap.id ℝ X) := by
  funext n
  cases n with
  | zero =>
    ext1 z
    ext1 x
    rw [show z = fun _ => (0:X) from Subsingleton.elim ..]
    change origin (FormalMultilinearSeries.id ℝ X 0).derivSeries x = x
    rw [origin_deriv,FormalMultilinearSeries.id_apply_one]
  | succ n =>
    rw [constFormalMultilinearSeries_apply_succ]
    exact FormalMultilinearSeries.derivSeries_eq_zero _
      (FormalMultilinearSeries.id_apply_of_one_lt _ _ _ (by omega : 1 < n+1+1))

theorem slope_zero (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (up : Bool) : slope w J R up 0 = Series.identity ℕ X X := by
  rw [slope,lagCut_zero]
  funext s
  rw [time_zero,Ordinary.argument,ite_eq_left rfl,identity_derivative]
  rfl

def src (up : Bool) (i : ℕ) := if up then i else i+1
def dst (up : Bool) (i : ℕ) := if up then i+1 else i

theorem Stacked.index {D : ℕ → Family ℕ X Y} (h : Stacked l D) (up : Bool) :
    Stacked l (fun i => D (src up i)) ∧ Stacked l (fun i => D (dst up i)) := by
  cases up
  · exact ⟨h.advance,h⟩
  exact ⟨h,h.advance⟩

theorem Parallel.index {D D' : ℕ → Family ℕ X Y} (h : Parallel l w v D D')
    (hw : PositiveScale l w) (up : Bool) :
    Parallel l w v (fun i => D (src up i)) (fun i => D' (src up i)) ∧
      Parallel l w v (fun i => D (dst up i)) (fun i => D' (dst up i)) := by
  cases up
  · exact ⟨h.advance hw,h⟩
  exact ⟨h,h.advance hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
