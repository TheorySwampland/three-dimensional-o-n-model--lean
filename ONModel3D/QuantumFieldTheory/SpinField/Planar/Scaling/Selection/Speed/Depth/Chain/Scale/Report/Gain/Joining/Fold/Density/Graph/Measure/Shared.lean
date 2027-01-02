module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Range

/-! The full panel at a signed visit and the original one agree after substitution on the shared depth interval. Both corners use the same integer row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)
open Profile (unitSeries unit_graded unit_zero path_mul path_inv path_root)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {U V : ℤ → Expansion ℕ A X} {s j k s' j' : ℕ} {P : Profile.Panel A}
    {g : P.Test → X → Direction}

open Meet (PositiveScale)
open Meet.Weight (actual threshold)
open Lag.Ordinary (argument)
open Lag.Panel (Same localWords)
open Reconcile.Rebase (visit chart)
open Depth (move)
open Actual Filter
open Meet.Resolvent (Sequence)

variable [Fintype A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Meet.Reading.Tests A E} {a : ℕ → E →L[ℝ] ℝ} {u : ℕ → Row D X}
    {l : Filter ℕ} {w J J' : ℕ → ℝ}
    {Z : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}

def Shared (w J : ℕ → ℝ) (U : ℤ → Expansion ℕ A X)
    (Z : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))) (s k : ℕ) : Prop :=
  ∀ i : ℤ, (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s → i.natAbs ≤ actual w J s →
    ∀ j j' : ℕ, j ≤ actual w J s → j' ≤ actual w J (move i s) → (j':ℤ) = j+i →
      ∀ P : Profile.Panel A, Aligned P U s j (move i s) j' k (argument Z s i)

theorem shared (hw : PositiveScale l w) (hJ : Depth.Common l w J')
    (hn : ∀ᶠ s in l, actual w J' s ≤ actual w J s) (hz : ∀ s, Z s 0 = 0)
    (h : ∀ᶠ s in l, ∀ j ≤ actual w J s, 1 ≤ actual w J s →
      Same (chart Z s j) U (localWords (a (Reconcile.Rebase.visit s j)) (u (Reconcile.Rebase.visit s j))) s j)
    (hp : ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
      i.natAbs ≤ actual w J s → ∀ j j' : ℕ, j ≤ actual w J s → j' ≤ actual w J (move i s) →
      (j':ℤ) = j+i → Lag.Align.Through k ((chart Z (move i s) j').comp (argument Z s i))
        (chart Z s j)) :
    ∀ᶠ s in l, Shared w J' U Z s k := by
  have h₀ : ∀ᶠ s in l, 1 ≤ actual w J s ∧ actual w J' s ≤ actual w J s := by
    filter_upwards [hw.large,hn,(Coupling.graph_room hw hJ).interior 1] with s hs hi he
    have ht := Meet.lower_depth w 1 s
    rw [Nat.cast_one,one_mul] at ht
    exact ⟨((Nat.one_le_cast.mp (hs.trans ht)).trans he).trans hi,hi⟩
  have hzero (s j : ℕ) : chart Z s j 0 = 0 := Actual.Window.direction_zero hz _ _
  filter_upwards [h,hp,h₀,hw.large,Lag.Ordinary.previous hw hJ (h.and h₀)]
    with s hs hp' ht hl hv i hi hi' j j' hj hj' he P
  obtain ⟨hs',ht'⟩ := hv i hi
  have hq := hi.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ht.2) (zero_le_one.trans hl)))
  have he' : Reconcile.Rebase.visit (move i s) j' = Reconcile.Rebase.visit s j := by
    rw [Reconcile.Rebase.visit,Reconcile.Rebase.same_time,show i-(j':ℤ) = -(j:ℤ) by omega]
    rfl
  have hj₁ := hj.trans ht.2
  have hj₂ := hj'.trans ht'.2
  have hu := hs' j' hj₂ ht'.1
  rw [he'] at hu
  exact aligned (hs j hj₁ ht.1) hu (hzero _ _) (hzero _ _) (Lag.Ordinary.argument_zero hz s i)
    (hp' i hq (hi'.trans ht.2) j j' hj₁ hj₂ he) P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
