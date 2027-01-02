module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Folded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Claim

/-! Use one positive projection rate at all Taylor degrees up to the prescribed order. The estimate is still on the underlying physical visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Flow.Mark (Book)
open WordJet PowerSeries
open scoped Classical Topology

variable {X I ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (b : Book κ) (B : F.Solvable ι N r o V)
    (G : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    (u : Module.Basis I ℝ X) {s h j k : ℕ} {t : ℤ} {x y : X} {A : ℝ}


open Meet.Weight (actual)
open TreeJet (late later_iff)
open Real (exp)
open Reconcile.Projection.Column (Claim)

variable {l : Filter ℕ} {w J : ℕ → ℝ}

def Projected (k s h : ℕ) (e : ℝ) : Prop :=
  ∀ q ≤ k, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ c,
    |Lag.Axis.observable b G s h (Lag.Axis.scale F 0 h) c x y q -
      ∑ a, B.spread (c,a) * folded b B G s h h x y q a| ≤ e

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem projection (h : ∀ q, Claim B b G l (actual w J) q) (k : ℕ) :
    ∃ N : ℕ, ∃ A ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l,
      ∀ j, N ≤ j → j ≤ actual w J s → Projected b B G k s j (A * exp (-c*j)) := by
  suffices ∃ c > (0:ℝ), ∀ᶠ z in late l (actual w J),
      Projected b B G k z.1 z.2 (exp (-c*z.2)) by
    obtain ⟨c,hc,hu⟩ := this
    obtain ⟨N,hN⟩ := (later_iff (f := fun s h => Projected b B G k s h (exp (-c*h)))).mp hu
    refine ⟨N,1,zero_le_one,c,hc,?_⟩
    filter_upwards [hN] with s hs j hj hj'
    rw [one_mul]
    exact hs j (mem_Icc.mpr ⟨hj,hj'⟩)
  induction k with
  | zero =>
    obtain ⟨c,hc,hp⟩ := h 0
    refine ⟨c,hc,?_⟩
    filter_upwards [hp] with z hz q hq
    rw [show q = 0 by omega]
    exact hz
  | succ k ih =>
    obtain ⟨c,hc,hp⟩ := ih
    obtain ⟨d,hd,hu⟩ := h (k+1)
    refine ⟨min c d,lt_min hc hd,?_⟩
    filter_upwards [hp,hu] with z hz he q hq x hx y hy i
    rcases Nat.eq_or_lt_of_le hq with rfl|hq
    · exact (he x hx y hy i).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (Nat.cast_nonneg _)))
    exact (hz q (Nat.le_of_lt_succ hq) x hx y hy i).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
