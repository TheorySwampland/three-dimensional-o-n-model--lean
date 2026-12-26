module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Sample
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Columns

/-! The dyadic-table fields needed for the pointwise upper estimate.
The matrix in the table is definitionally the spectral transverse kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Filter Moderate PhaseDiagram MeasureTheory Finset
open scoped Classical
open scoped Topology
variable {N : ℕ+} {a b c d : Fin N} {k : ℕ} {β h s u t L C : ℝ}

theorem dyadic_model (hab : a ≠ b) (hβ : 0 < β) (w : Pressure.Window β a b k u s h) :
    Model hab (dyadicAction β a b k s h) h :=
  model hab (dyadicProjection k) hβ.le w.plane w.hpos.le

theorem basic (hab : a ≠ b) (hβ : 0 < β) (w : Pressure.Window β a b k u s h)
    (t L : ℝ) (ω : DyadicTorus k → Bool) (σ : Space N (DyadicTorus k)) :
    Upper.Basic (data hab (dyadicAction β a b k s h) t L ω σ) h :=
  (dyadic_model hab hβ w).data_basic t L ω σ

theorem columns (hab : a ≠ b) (hβ : 0 < β) (w : Pressure.Window β a b k u s h)
    (hu : Sign.Small u) (t : ℝ) (ω : DyadicTorus k → Bool) (σ : Space N (DyadicTorus k)) :
    Upper.Columns (data hab (dyadicAction β a b k s h) t (Upper.slack u) ω σ) u (Upper.slack u) := by
  rw [dyadicAction, Compare.pendantAction_eq]
  exact Sign.look_columns hu (Compare.easy_pendant hab hβ.le w.plane w.hpos.le)
    source (sink (dyadicProjection k)) (chosen ω) σ Sum.inr _
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem sample (hab : a ≠ b) (hβ : 0 < β) (w : Pressure.Window β a b k u s h)
    (ht : 0 < t) (hL : 8 ≤ L) (ω : DyadicTorus k → Bool) (σ : Space N (DyadicTorus k)) :
    Upper.Sample (data hab (dyadicAction β a b k s h) t L ω σ) t L :=
  (dyadic_model hab hβ w).sample ht hL ω σ

theorem tame_expense (hab : a ≠ b) (hβ : 0 < β) (w : Pressure.Window β a b k u s h)
    (ht : 0 < t) (hL : 8 ≤ L) (M : ℝ) (ω : DyadicTorus k → Bool) :
    Variance.Tame (fun σ => Upper.expense h t M (data hab (dyadicAction β a b k s h) t L ω σ)) := by
  have g := dyadic_model hab hβ w
  have hc : Continuous (fun σ => Upper.expense h t M
      (data hab (dyadicAction β a b k s h) t L ω σ)) := by
    unfold Upper.expense
    exact continuous_const.mul ((continuous_const.mul (continuous_finsetSum _
      fun i _ => g.continuous_diag ht hL ω i)).add (continuous_const.mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          g.continuous_pair ht hL ω i j)))
  exact ⟨hc.measurable, Record.exists_bound hc⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
