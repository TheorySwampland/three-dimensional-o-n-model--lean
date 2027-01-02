module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample

/-! Positive shifts are read at their actual time. The identity between two paths to the same endpoint holds through every fixed order, including the zero shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Finset Filter Asymptotics Meet Selection.Path Selection.Path.Series Network
open Lag
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Lag.Align (Through)
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p : Family ℕ X Y} {d : ℕ → X}
    {l : Filter ℕ} {w J : ℕ → ℝ}

def future (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X Y) (i : ℕ) :=
  Clock.signed R p (i:ℤ)

theorem future_zero (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X Y) :
    future R p 0 = p := Clock.signed_zero R p

theorem future_growth (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (hp : BoundedCoeff l p) :
    Ordinary.Light l (lagCut w J (future R p)) := by
  intro ε hε n
  obtain ⟨M,hM,h⟩ := ((Ordinary.argument_growth hR).comp (Ordinary.past_growth hw hJ hp)) n ε hε
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with s hs i
  by_cases hi : (i:ℝ) ≤ Meet.Weight.threshold w J s
  · simpa only [lagCut,ite_eq_left hi,future,Clock.signed,Ordinary.past,Green.discount,
      Int.natAbs_natCast] using hs (i:ℤ)
  rw [lagCut,ite_eq_right hi,FormalMultilinearSeries.zero_apply,norm_zero]
  exact mul_nonneg hM (Real.exp_pos _).le

local notation "arg" => fun (s i : ℕ) => Ordinary.argument R s (i:ℤ)

theorem Forward.cocycle (hf : Forward l w J R v) (hw : PositiveScale l w)
    (hJ : Depth.Common l w J) (n : ℕ) :
    ∀ᶠ s in l, ∀ i : ℕ, i+1 ≤ actual w J s → i ≤ actual w J (s+1) →
      Through n (((arg) (s+1) i).comp (Move.renewal v s)) ((arg) s (i+1)) := by
  filter_upwards [hf n,(Contact.shifted hw hJ le_rfl).eventually (hf n)] with s hs ht i
  induction i with
  | zero =>
    intro hi _
    have h := hs 0 hi
    rw [Nat.add_zero,Nat.cast_zero,Ordinary.argument,ite_eq_left rfl,
      FormalMultilinearSeries.comp_id] at h
    change Through n ((Ordinary.argument R (s+1) (0:ℤ)).comp _) _
    rw [Ordinary.argument,ite_eq_left rfl,Through.id (Move.renewal_zero _ _)]
    exact h
  | succ i ih =>
    intro hi hi'
    have he := (ht i hi').comp (Through.refl n (Move.renewal v s))
    rw [FormalMultilinearSeries.comp_assoc,show s+1+i = s+(i+1) by omega] at he
    exact he.symm.trans (((Through.refl _ _).comp (ih (by omega) (by omega))).trans
      (hs (i+1) hi))

theorem Forward.same (hf : Forward l w J R v) (hw : PositiveScale l w)
    (hJ : Depth.Common l w J) (p : Family ℕ X Y) (n : ℕ) :
    ∀ᶠ s in l, ∀ i : ℕ, i+1 ≤ actual w J s → i ≤ actual w J (s+1) →
      Through n ((future R p i (s+1)).comp (Move.renewal v s)) (future R p (i+1) s) := by
  filter_upwards [hf.cocycle hw hJ n] with s hs i hi hi'
  rw [future,future,Clock.signed,Clock.signed,FormalMultilinearSeries.comp_assoc,
    show move (i:ℤ) (s+1) = move ((i+1:ℕ):ℤ) s by unfold move; omega]
  exact (Through.refl _ _).comp (hs i hi hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
