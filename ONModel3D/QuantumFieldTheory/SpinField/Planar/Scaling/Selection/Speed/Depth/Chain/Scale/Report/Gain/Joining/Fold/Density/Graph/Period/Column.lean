module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Column

/-! The signed measured column is projected after differentiation. Truncation at the common physical threshold is compatible with the pointwise Cauchy product. -/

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


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Family ℕ X (X →L[ℝ] Y)} {T : Y →L[ℝ] G}

private theorem cut_product {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (w J : ℕ → ℝ) (M : A →L[ℝ] B →L[ℝ] C)
    (D D' : ℕ → Family ℕ X A) (H : ℕ → Family ℕ X B)
    (he : ∀ i s : ℕ, (i:ℝ) ≤ Meet.Weight.threshold w J s → D i s = D' i s) :
    lagCut w J (fun i => Series.product M (D i) (H i)) =
      fun i => Series.product M (D' i) (lagCut w J H i) := by
  funext i s n
  by_cases hi : (i:ℝ) ≤ Meet.Weight.threshold w J s
  · simp only [lagCut,ite_eq_left hi,Series.product,he i s hi]
  simp only [lagCut,ite_eq_right hi,Series.product,FormalMultilinearSeries.zero_apply]
  symm
  refine sum_eq_zero fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [dite_eq_left h,← norm_eq_zero]
  exact le_antisymm
    ((Series.block_bound M _ _ _).trans_eq (by rw [norm_zero,mul_zero])) (norm_nonneg _)

def projected (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (T : Y →L[ℝ] G) (U : Family ℕ X (X →L[ℝ] Y)) (t : ℤ) : Family ℕ X (X →L[ℝ] G) :=
  fun s => if (t.natAbs:ℝ) ≤ Meet.Weight.threshold w J s then
    outer_response T (Density.Phase.column R U t) s else 0

private theorem cut_project (w J : ℕ → ℝ)
    (T : Y →L[ℝ] G) (p : ℕ → Family ℕ X (X →L[ℝ] Y))
    (h : ℕ → Family ℕ X (X →L[ℝ] X)) :
    lagCut w J (fun i => outer_response T (p i ⋄ h i)) =
      fun i => outer_response T (lagCut w J p i ⋄ lagCut w J h i) := by
  have h₁ : lagCut w J (fun i => p i ⋄ h i) =
      fun i => lagCut w J p i ⋄ lagCut w J h i :=
    cut_product w J (ContinuousLinearMap.compL ℝ X X Y) p (lagCut w J p) h
      (fun i s hi => (ite_eq_left hi).symm)
  have h₂ : lagCut w J (fun i => outer_response T (p i ⋄ h i)) =
      fun i => outer_response T (lagCut w J (fun i => p i ⋄ h i) i) :=
    cut_product w J (ContinuousLinearMap.compL ℝ X Y G)
      (fun _ => Move.fixed X T) (fun _ => Move.fixed X T) (fun i => p i ⋄ h i)
      (fun _ _ _ => rfl)
  exact h₂.trans (congrArg (fun z : ℕ → Family ℕ X (X →L[ℝ] Y) =>
    fun i => outer_response T (z i)) h₁)

theorem projected_eq (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (T : Y →L[ℝ] G) (U : Family ℕ X (X →L[ℝ] Y)) (up : Bool) :
    (fun i => projected w J R T U (time up i)) =
      fun i => outer_response T (sample w J R U up i ⋄ slope w J R up i) := by
  unfold sample slope
  refine Eq.trans ?_ (cut_project w J T (fun i => Clock.signed R U (time up i))
    (fun i s => (Ordinary.argument R s (time up i)).derivSeries))
  funext i s
  rw [projected,time_abs,lagCut,Density.Phase.column]

theorem projected_zero :
    Close l w (projected w J R T U 0) (outer_response T U) := by
  have he : projected w J R T U 0 = outer_response T (U ⋄ Series.identity ℕ X X) := by
    have h := congrFun (projected_eq w J R T U true) 0
    rw [time_zero,sample,lagCut_zero,time_zero,Clock.signed_zero,slope_zero] at h
    exact h
  rw [he]
  exact (identity_ok.before U).right _ (bounded_constant T)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
