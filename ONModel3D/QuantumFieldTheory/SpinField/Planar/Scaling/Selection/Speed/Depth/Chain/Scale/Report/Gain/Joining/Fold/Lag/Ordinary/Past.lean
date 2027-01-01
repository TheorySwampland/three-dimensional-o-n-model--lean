module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column

/-! All shifted rows are transformations of one physical series. The common time depth puts every retained visit in the same eventual set. -/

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

theorem previous (hw : PositiveScale l w) (hJ : Depth.Common l w J) {p : ℕ → Prop}
    (hp : ∀ᶠ s in l, p s) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ Weight.threshold w J s → p (move i s) := by
  have hr := Contact.room hw hJ.nonneg hJ.room
  filter_upwards [hJ.contains hw hp 1,hr.depths 1 le_rfl] with s hs ht i hi
  have hh : (Nat.dist s (move i s) : ℝ) ≤ i.natAbs := by
    exact_mod_cast (show Nat.dist s (move i s) ≤ i.natAbs by unfold move Nat.dist; omega)
  rw [one_mul] at hs
  have hz : 0 ≤ Weight.threshold w J s := Real.sqrt_nonneg _
  exact Depth.inside (Nat.cast_lt.mp ((hh.trans (hi.trans ((Weight.lower le_rfl hz).trans
    (Nat.cast_le.mpr ht)))).trans_lt hs))

def past (w J : ℕ → ℝ) (p : Family ℕ X G)
    (s : ℕ) (i : ℤ) : FormalMultilinearSeries ℝ X G :=
  if (i.natAbs:ℝ) ≤ Weight.threshold w J s then p (move i s) else 0

theorem past_growth (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hp : BoundedCoeff l p) :
    Meet.Trajectory.Growth l (past w J p) := by
  intro n
  obtain ⟨M,hM,hm⟩ := (hp n).exists_pos
  refine (Meet.Trajectory.Mild.const l M).mono ?_
  filter_upwards [previous hw hJ hm.bound] with s hs i
  by_cases hi : (i.natAbs:ℝ) ≤ Weight.threshold w J s
  · simpa only [past,ite_eq_left hi,norm_one,mul_one] using hs i hi
  rw [past,ite_eq_right hi,FormalMultilinearSeries.zero_apply,norm_zero]
  exact hM.le

def argument (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (s : ℕ) (i : ℤ) :=
  if i = 0 then FormalMultilinearSeries.id ℝ X 0 else
    Actual.Window.direction R (fun _ => i) s

theorem argument_zero (hR : ∀ s, R s 0 = 0) (s : ℕ) (i : ℤ) :
    argument R s i 0 = 0 := by
  by_cases hi : i = 0
  · rw [argument,ite_eq_left hi]
    ext x
    simp
  rw [argument,ite_eq_right hi]
  exact Actual.Window.direction_zero hR _ _

theorem argument_growth (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) :
    Meet.Trajectory.Growth l (argument R) := by
  intro n
  let L := ContinuousLinearMap.fst ℝ X (E →L[ℝ] ℝ)
  let W := FormalMultilinearSeries.id ℝ X 0 n
  have h₁ := (Meet.Trajectory.Mild.const l ‖L‖).mul (hR n).norm
  refine ((Meet.Trajectory.Mild.const l ‖W‖).add h₁).mono (.of_forall fun s i => ?_)
  by_cases hi : i = 0
  · rw [argument,ite_eq_left hi]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg L) (norm_nonneg _))
  rw [argument,ite_eq_right hi]
  exact (L.norm_compContinuousMultilinearMap_le (layer (R s) i n)).trans (le_add_of_nonneg_left
    (norm_nonneg W))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
