module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Units
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Single-plane detection with a movable inner radius. Given
a polynomial initial price, one extra power in the wall transfer
pays for that radius after the reflected error vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (predictionComparison prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel (Experiment Marks)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular step localAction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}

def Price (l : Filter ι) (N : ι → ℕ) (s : ℝ) (p : ℕ) (A : ℝ) (X : ι → Probe) : Prop :=
  ∀ᶠ i in l, IsBoundedObservable (X i) ∧ DependsOn (X i) (box ⌊s*N i⌋₊ : Set Site) ∧
    s^p * prediction (X i) ⌊s*N i⌋₊ ≤ A

def Invisible (l : Filter ι) (N : ι → ℕ) (s : ℝ) (X : ι → Probe) : Prop :=
  Tendsto (fun i => mirror (freeState betaChi) (X i) ⌊s*N i⌋₊) l (𝓝 0)

theorem detect_at (hn : Tendsto N l atTop) (hA : 0 < A) (hr : 0 < r) (p : ℕ) :
    ∃ D > (0:ℝ), ∀ s ∈ Set.Ioo 0 (r/4), ∀ X : ι → Probe,
      Price l N s p A X → Invisible l N s X →
      ∀ᶠ i in l, prediction (X i) ⌊r*N i⌋₊ ≤ D*s := by
  obtain ⟨C,hC,htr⟩ := transfers free_at_chi Current.bounded_twist
    (Nat.cast_nonneg (α := ℝ) (p+1))
  let c := (r/2)^(p+1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨C*(A/c+1),by positivity,?_⟩
  intro s hs X hX he
  have hs₀ := hs.1
  have ht := (tendsto_nat_floor_mul_atTop _ hs₀).comp hn
  have hv : Tendsto (fun i => (⌊r*N i⌋₊:ℝ)/N i) l (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  unfold Invisible at he
  filter_upwards [hX,ht.eventually htr,hn.eventually_gt_atTop 0,
    hv.eventually_const_le (half_lt_self hr),he.eventually_le_const hs₀] with i hi hu hn' hv' he'
  let n := ⌊r*N i⌋₊
  let k := ⌊s*N i⌋₊
  have hN : 0 < (N i:ℝ) := Nat.cast_pos.mpr hn'
  have h₀ : r/2*N i ≤ (n:ℝ) := (le_div_iff₀ hN).mp hv'
  have h₁ : (k:ℝ) ≤ s*N i := Nat.floor_le (by positivity)
  have h₂ : 2*k ≤ n := by
    exact_mod_cast (show 2*(k:ℝ) ≤ n by
      linarith only [h₀,h₁,mul_lt_mul_of_pos_right hs.2 hN])
  have hp := hu n h₂ _ hi.1 hi.2.1 ((n:ℝ)^(p+1)*s) (by positivity)
    (fun v hv hn => by
      rw [Real.rpow_natCast]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) _)
        ((mirror_antitone free_at_chi (inBox_bounded _ hi.1 hi.2.1) le_rfl
          (by change 2*k ≤ v at hv; omega)).trans he') (mirror_nonneg ..) (by positivity))
  simp only [Real.rpow_natCast] at hp
  have h₃ : (k:ℝ)^(p+1) * prediction (X i) k ≤ (N i:ℝ)^(p+1) * (s*A) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ _)
      (prediction_nonneg ..)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hi.2.2 hs₀.le) (pow_nonneg hN.le (p+1)))
    unfold k
    exact le_of_eq (by ring)
  have h₄ : (N i:ℝ)^(p+1)*(s*A) ≤ (n:ℝ)^(p+1)*(s*A/c) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ _)
      (by positivity : 0 ≤ s*A/c))
    rw [mul_pow,← show c = (r/2)^(p+1) from rfl]
    field_simp
    exact le_rfl
  have hpos : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h₀
  refine le_of_mul_le_mul_left ?_ (pow_pos hpos (p+1))
  exact hp.trans ((mul_le_mul_of_nonneg_left (add_le_add (h₃.trans h₄) le_rfl) hC.le).trans_eq
    (by ring))

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
