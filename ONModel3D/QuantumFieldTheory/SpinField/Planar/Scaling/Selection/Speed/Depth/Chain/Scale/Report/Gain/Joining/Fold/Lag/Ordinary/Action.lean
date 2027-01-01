module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Past
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Equation

/-! Apply the previous visit’s solved ordinary table to the same displacement coordinates as the insertion. Moving the table and substituting its rates commute exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Meet Selection.Path Selection.Path.Series Network
open Move
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer Growth)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X G}

def action (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X G)
    (i : ℕ) : Family ℕ X G :=
  fun s => (p (move (-(i:ℤ)) s)).comp (argument R s (-(i:ℤ)))

theorem action_zero (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X G) :
    action R p 0 = p := by
  funext s
  simp [action,move,argument,FormalMultilinearSeries.comp_id]

theorem action_origin (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X G)
    (i s : ℕ) :
    origin (action R p i s) = origin (p (move (-(i:ℤ)) s)) := by
  rw [action,origin_comp]

theorem action_growth (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (hp : BoundedCoeff l p) :
    Light l (lagCut w J (action R p)) := by
  intro ε hε n
  obtain ⟨M,hM,h⟩ := ((argument_growth hR).comp (past_growth hw hJ hp)) n ε hε
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with s hs i
  by_cases hi : (i:ℝ) ≤ Meet.Weight.threshold w J s
  · have he : ((-(i:ℤ)).natAbs:ℝ) ≤ Meet.Weight.threshold w J s := by simpa using hi
    simpa only [lagCut,ite_eq_left hi,action,past,ite_eq_left he,Green.discount,
      Int.natAbs_neg,Int.natAbs_natCast] using hs (-(i:ℤ))
  rw [lagCut,ite_eq_right hi,FormalMultilinearSeries.zero_apply,norm_zero]
  exact mul_nonneg hM (Real.exp_pos _).le

theorem action_atTable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X G)
    (a : FormalMultilinearSeries ℝ G H) (z : G) (i : ℕ) :
    action R (atTable a z p) i = atTable a z (action R p i) :=
  funext fun s => Series.substitute_comp a z (p (move (-(i:ℤ)) s)) (argument R s (-(i:ℤ)))

theorem past_limit {z : G} (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hp : Tendsto (fun s => origin (p s)) l (𝓝 z)) {q : G → Prop}
    (hq : ∀ᶠ x in 𝓝 z, q x) :
    ∀ᶠ s in l, ∀ i : ℕ, (i:ℝ) ≤ Meet.Weight.threshold w J s → q (origin (action R p i s)) := by
  filter_upwards [previous hw hJ (hp.eventually hq)] with s hs i hi
  rw [action_origin]
  exact hs _ (by simpa using hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
