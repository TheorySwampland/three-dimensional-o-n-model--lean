module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Past
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Return the zero-lag measurement at the new visit to its actual depth. Pay for substituting the signed displacement once for all lower coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Meet Network Selection.Path Selection.Path.Series
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Lag.Panel (pullPrice price_mild)
open Real (exp)
open scoped Classical Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {X ι : Type} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

theorem finite (hK : RefinedField l w J K) (k : ℕ) :
    ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l,
      ∀ h, N ≤ h → h ≤ actual w J s → ∀ q ≤ k,
        ‖K 0 h s q - lagCut w J (rawColumn w J K) 0 s q‖ ≤ B * exp (-c*h) := by
  rw [lagCut_zero]
  induction k with
  | zero =>
    obtain ⟨C,_,c,hc,B,hB,hu⟩ := hK.compare_depth 0
    refine ⟨Meet.Weight.start C ((0:ℕ):ℝ),B,hB,c,hc,?_⟩
    filter_upwards [hu] with s hs h h₀ hh q hq
    rw [show q = 0 by omega]
    exact hs 0 h h₀ hh
  | succ k ih =>
    obtain ⟨N,B,hB,c,hc,hu⟩ := ih
    obtain ⟨C,_,d,hd,A,hA,hv⟩ := hK.compare_depth (k+1)
    refine ⟨max N (Meet.Weight.start C ((0:ℕ):ℝ)),max A B,hA.trans (le_max_left ..),
      min c d,lt_min hc hd,?_⟩
    filter_upwards [hu,hv] with s hs ht h h₀ hh q hq
    rcases Nat.eq_or_lt_of_le hq with rfl|hq
    · refine (ht 0 h ((le_max_right ..).trans h₀) hh).trans ?_
      exact mul_le_mul (le_max_left ..)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (min_le_right ..)) (Nat.cast_nonneg _))) (Real.exp_pos _).le
        (hA.trans (le_max_left ..))
    refine (hs h ((le_max_left ..).trans h₀) hh q (Nat.le_of_lt_succ hq)).trans ?_
    exact mul_le_mul (le_max_right ..)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))) (Real.exp_pos _).le
      (hA.trans (le_max_left ..))

variable [FiniteDimensional ℝ X] {I : Type} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

theorem resolution (b : Module.Basis I ℝ X) (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    {D : ℕ → ℕ → ℝ → Prop}
    (hD : ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l,
      ∀ h, N ≤ h → h ≤ actual w J s → D s h (B * exp (-c*h)))
    (hR : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s))) (k : ℕ) :
    ∃ N : ℕ, ∃ A ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l,
      ∀ t : ℤ, t.natAbs ≤ actual w J s → ∀ j : ℕ, 2*N ≤ j → 2*t.natAbs ≤ j →
      ∀ h : ℕ, (h:ℤ) = j+t → h ≤ actual w J (move t s) →
      ∃ e ≥ (0:ℝ), pullPrice b (Lag.Ordinary.argument R s t) k * e ≤ A * exp (-c*j) ∧
        D (move t s) h e := by
  obtain ⟨N,B,hB,c,hc,hu⟩ := hD
  obtain ⟨C,hC,hp⟩ := price_mild b (Lag.Ordinary.argument_growth hR) k
    (c/4) (by positivity)
  refine ⟨N,C*B,by positivity,c/4,by positivity,?_⟩
  filter_upwards [hp,nearby hw hJ hu] with s hs ht t ht' j hj hd h hh hh'
  refine ⟨B*exp (-c*h),by positivity,?_,?_⟩
  · have hu := (Real.le_norm_self _).trans (hs t)
    change pullPrice b (Lag.Ordinary.argument R s t) k ≤ C*exp (c/4*t.natAbs) at hu
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B*exp (-c*h))).trans ?_
    rw [mul_mul_mul_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have ha : (t.natAbs:ℝ) ≤ j := Nat.cast_le.mpr (by omega)
    have hb : (j:ℝ) ≤ 2*h := by exact_mod_cast (show j ≤ 2*h by omega)
    linarith only [mul_le_mul_of_nonneg_left ha hc.le,mul_le_mul_of_nonneg_left hb hc.le]
  exact ht t ht' h (by omega) hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
