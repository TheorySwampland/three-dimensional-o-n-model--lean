module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! High differences of a single bounded reading have arbitrary power prediction decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Critical NonGaussian Stress.Fixed
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
open Stress.Fixed.Shell (mirror)
open Stress.Fixed.Construction (prediction_le_integral freeCube)
open Stress.Fixed.Construction.Displacement (inBox_bounded)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}

theorem jump_size (hx : ∀ σ, |X σ| ≤ 1) (u : Site) (b : ℕ) (σ : SpinConfiguration 2) :
    |jump u b X σ| ≤ 2^b := by
  induction b generalizing σ with
  | zero => simpa only [jump,pow_zero] using hx σ
  | succ b ih =>
    rw [jump,Pi.sub_apply,pow_succ',two_mul]
    exact (abs_sub ..).trans (add_le_add (ih _) (ih _))

theorem mirror_unit (hx : ∀ σ, |X σ| ≤ 1) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : ℕ) : mirror ν X h ≤ 1 := by
  unfold mirror
  rw [Real.sqrt_le_iff]
  refine ⟨zero_le_one,(le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs,one_pow]
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun σ => ?_)).trans_eq
    (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hx _)).trans (hx _)

theorem jump_start (hX : Continuous X) (hx : ∀ σ, |X σ| ≤ 1) (u : Site) (b : ℕ)
    {n : ℕ} (hn : 1 ≤ n) : prediction (jump u b X) n ≤ 2^b := by
  have hf : IsBoundedObservable (jump u b X) := .of_continuous (continuous_jump hX b u)
  have hi := hf.integrable (freeCube n)
  refine (prediction_le_integral hn hf.1 hi).trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hi.abs (integrable_const _) (jump_size hx u b)

theorem jump_prediction (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ ∀ r s R L : ℕ, 1 ≤ r → r+b*s ≤ R →
      2*(K*R) ≤ L → ∀ u ∈ box s, ∀ X : Observable, Continuous X →
      DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
      (L:ℝ)^b * prediction (jump u b X) L ≤ D * (R:ℝ)^b := by
  obtain ⟨C,hC,hc⟩ := Stress.Fixed.Shell.transfers hν ht (Nat.cast_nonneg (α := ℝ) b)
  obtain ⟨n,hn⟩ := eventually_atTop.mp hc
  simp only [Real.rpow_natCast] at hn
  obtain ⟨K,hK,hK',hK''⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (8*2^b)).and (eventually_ge_atTop n))).exists
  have hp := Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.cost_pos b
  refine ⟨K,hK,C*((K:ℝ)^b*2^b + Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.cost b),by positivity,?_⟩
  intro r s R L hr hR hL u hu X hX hloc hx
  have ha := inBox_bounded ν (.of_continuous hX) hloc
  have hb := jump_support ha hν hu b
  have hr' : 1 ≤ R := by omega
  have hm : R ≤ K*R := Nat.le_mul_of_pos_left _ hK
  have hk : K ≤ K*R := Nat.le_mul_of_pos_right _ hr'
  have he := hn (K*R) (hK''.trans hk) L hL _
    (.of_continuous (continuous_jump hX b u)) (hb.enlarge (hR.trans hm)).dependsOn
    (Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.cost b * (R:ℝ)^b) (by positivity)
  have hg : ∀ h : ℕ, 2*(K*R) ≤ h → h ≤ L →
      (h:ℝ)^b * mirror ν (jump u b X) h ≤ Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.cost b * (R:ℝ)^b := by
    intro h hl _
    have hd : 8*R ≤ h / 2^b := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^b),mul_right_comm]
      exact (Nat.mul_le_mul_right R hK').trans (by omega)
    exact (gradient hν ha hu hr hR hd).trans (mul_le_of_le_one_right
      (by positivity) (mirror_unit hx ν _))
  refine (he hg).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (jump_start hX hx u b (hr'.trans hm))
      (by positivity)) le_rfl) hC.le).trans_eq ?_)
  rw [Nat.cast_mul,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
