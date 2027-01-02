module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose one entrance depth for the approaching column before requesting a smaller exponential growth rate. The physical estimate at rate one pays the finite range below the rate-dependent entrance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis

open Finset Network Critical Reference WordJet PowerSeries Filter
open Network.Flow.Mark (Book)
open Relay
open Meet.Weight (actual)
open Real (exp)
open scoped Classical Topology

variable {κ ι X I : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (b : Book κ) (B : F.Solvable ι N r o V)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    {l : Filter ℕ} {w J : ℕ → ℝ}
open TreeJet (late later_iff)

def Estimated (l : Filter ℕ) (T : ℕ → ℕ) (F : Flow.Frame κ) (b : Book κ)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction) : Prop :=
  ∀ k : ℕ,
    (∀ ε > (0:ℝ), ∀ᶠ z in late l T, ∀ i : ℕ, 4*i ≤ z.2 →
      ∀ c x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      |observable b E z.1 z.2 (scale F i z.2) c x y k| ≤ exp (ε*z.2)) ∧
    ∃ δ > (0:ℝ), ∀ᶠ z in late l T, ∀ i : ℕ, 4*i+1 ≤ z.2 →
      ∀ c x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      |observable b E z.1 (z.2-1) (scale F i (z.2-1)) c x y k -
        observable b E z.1 z.2 (scale F i z.2) c x y k| ≤ exp (-δ*z.2)

variable {E b} (h : Estimated l (actual w J) F b E) (he : F.ends = b.ends)
include h he

theorem growth (u : Module.Basis I ℝ X) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Lag.Growth l w J (column u B E) := by
  intro n ε hε
  obtain ⟨D,hD⟩ := Band.interval.mp ((h n).1 ε hε)
  refine ⟨D,cost u ι n * fee B,mul_nonneg (cost_nonneg ..) (fee_nonneg B),?_⟩
  filter_upwards [hD] with s hs i j hd hi hj
  rw [column,mul_assoc]
  refine sample_bound u (mul_nonneg (fee_nonneg _) (Real.exp_pos _).le) ?_
  intro r a x hx
  rw [outer_eq b B E he]
  exact folded B a _ (Real.exp_pos _).le fun c => hs _ (mem_Icc.mpr ⟨hd,hj⟩) i hi c x hx _ (hu r)

theorem entrance (u : Module.Basis I ℝ X) (hu : ∀ i, ‖u i‖ ≤ 1) :
    RefinedField l w J (column u B E) := by
  apply column_refined
  intro n
  obtain ⟨D,hD⟩ := Band.interval.mp ((h n).1 1 one_pos)
  obtain ⟨δ,hδ,hstep⟩ := (h n).2
  obtain ⟨L,hL⟩ := Band.interval.mp hstep
  let C := (D:ℝ)+L+4
  have hC : 1 ≤ C := by unfold C; linarith only [Nat.cast_nonneg (α := ℝ) D,Nat.cast_nonneg (α := ℝ) L]
  have hi (i : ℕ) : D+L+4*i ≤ Meet.Weight.start C i := by
    have hc := Nat.le_ceil (C*(1+(i:ℝ)))
    refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ hc)
    unfold C
    push_cast
    rw [mul_add,mul_one,add_mul,add_mul]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Nat.cast_nonneg (α := ℝ) i),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) i)]
  refine ⟨C,hC,δ,hδ,fee B,fee_nonneg B,?_,?_⟩
  · intro ε hε
    obtain ⟨D₀,h₀⟩ := Band.interval.mp ((h n).1 ε hε)
    refine ⟨fee B*exp D₀,mul_nonneg (fee_nonneg B) (Real.exp_pos _).le,?_⟩
    filter_upwards [h₀,hD] with s hs ht i hj r a x hx
    rw [outer_eq b B E he,mul_assoc]
    refine folded B a _ (by positivity) fun c => ?_
    have hi' := hi i
    by_cases hd : D₀ ≤ Meet.Weight.start C i
    · refine (hs _ (mem_Icc.mpr ⟨hd,hj⟩) i (by omega) c x hx _ (hu r)).trans ?_
      exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _))
    have h₁ := ht _ (mem_Icc.mpr ⟨by omega,hj⟩) i (by omega) c x hx _ (hu r)
    rw [one_mul] at h₁
    exact h₁.trans ((Real.exp_le_exp.mpr (Nat.cast_le.mpr (le_of_not_ge hd))).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp_iff.mpr
        (mul_nonneg hε.le (Nat.cast_nonneg _)))))
  filter_upwards [hL] with s hs i j hi' hj r a x hx
  have h₀ := hi i
  rw [outer_eq b B E he,outer_eq b B E he,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine folded B a _ (Real.exp_pos _).le fun c => ?_
  have h₁ := hs (j+1) (mem_Icc.mpr ⟨by omega,hj⟩) i (by omega) c x hx _ (hu r)
  exact h₁.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (Nat.le_succ _)) (neg_nonpos.mpr hδ.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis
end
