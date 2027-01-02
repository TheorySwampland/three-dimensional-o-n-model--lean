module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram
import Mathlib.Analysis.Analytic.Constructions

/-! Take the inverse after the zero-length readings have been combined. The single invertibility test is the original one at the diagonal physical table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Finset Network
open scoped Topology

namespace Schedule

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} (T : Schedule F) (o : F.Tables) (u : Flow.Wide)

open Reconcile.Projection
open Flow.Joint.Density (bridgeMatrix)
open scoped Ring

def gram (X : T.Input) : (κ → ℝ) →L[ℝ] κ → ℝ :=
  Flow.matrix (Flow.Frame.level 0 (T.chart o u X))

def inverse (X : T.Input) : (κ → ℝ) →L[ℝ] κ → ℝ :=
  Ring.inverse (T.gram o u X)

theorem chart_eq (hp : F.Paid N F.bound) :
    ∀ᶠ X in 𝓝 (T.base o u), ∀ (n : ℕ) (Y : Flow.Family → ℝ),
      (∀ q : Pair F, Flow.value F.cost F.period_pos (F.put o u.width (X (T.tick q n)))
        u.width (F.bridge q.1 q.2 n) = Y (F.bridge q.1 q.2 n)) →
      ∀ i j, T.chart o u X (n,i,j) = F.rung n * bridgeMatrix F Y n i j := by
  filter_upwards [T.formula o u hp] with X hx n Y he i j
  rw [hx]
  exact congrArg (F.rung n * ·) (sum_congr rfl fun q _ =>
    congrArg ((F.ends.left i q.1 * F.ends.right j q.2) * ·) (he q))

theorem gram_eq (hp : F.Paid N F.bound) :
    ∀ᶠ X in 𝓝 (T.base o u), ∀ Y : Flow.Family → ℝ,
      (∀ q : Pair F, Flow.value F.cost F.period_pos (F.put o u.width (X (T.tick q 0)))
        u.width (F.bridge q.1 q.2 0) = Y (F.bridge q.1 q.2 0)) →
      T.gram o u X = rawGram F Y := by
  filter_upwards [T.chart_eq o u hp] with X hx Y he
  refine Flow.matrix_ext fun i j => ?_
  rw [gram,Flow.entry_matrix,raw_entry,Flow.Frame.level,Flow.pullback_apply,
    pow_zero,one_mul]
  exact (hx 0 Y he i j).trans (one_mul _)

variable {o} {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (B : F.Solvable ι N r o V)

include B in
theorem inverse_analytic (hp : F.Paid N F.bound) :
    AnalyticAt ℝ (T.inverse o u) (T.base o u) := by
  have h₀ : T.gram o u (T.base o u) = rawGram F V := by
    refine (T.gram_eq o u hp).self_of_nhds V fun q => ?_
    rw [base,F.put_slice,B.steady u]
  have h₁ : IsUnit (T.gram o u (T.base o u)) := h₀.symm ▸ gram_unit B hp
  obtain ⟨v,hv⟩ := h₁
  have hi : AnalyticAt ℝ Ring.inverse (T.gram o u (T.base o u)) :=
    hv ▸ analyticAt_inverse v
  let L : Table.Map (ℕ × (κ × κ)) →L[ℝ] (κ → ℝ) →L[ℝ] κ → ℝ :=
    Flow.matrix.comp (Flow.Frame.level 0)
  have hm : AnalyticAt ℝ (T.gram o u) (T.base o u) :=
    (L.analyticAt (𝕜 := ℝ) _).comp (T.analytic o u)
  exact hi.comp hm

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
