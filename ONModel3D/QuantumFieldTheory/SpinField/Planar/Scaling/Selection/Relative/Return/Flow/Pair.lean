module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Integral
import Mathlib.Tactic.Ring

/-! The estimate for two reports uses a single absolute triple
product per pair of roots and the two endpoint prediction gains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

variable {J : Type} [Fintype J] (D : Channel I J)
    {F G : (I → Spin 2) → ℝ} {T : ℝ} {b : K → L → ℝ}

def sumCost (b : K → L → ℝ) := ∑ i, (A.amp i)^2 * ∑ j, (B.amp j)^2 * b i j

def tripleBound (F G : SpinSpace → ℝ) (b : K → L → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ i j,
    let P := D.join (A.scale (Real.sqrt t))
    charge P B g S (connected P g S (root A i) F) (root A i) G u j ≤ b i j

theorem joint_rate (hf : Continuous F) (hg : Continuous G) (hT : 0 < T)
    (h : tripleBound A B g S D F G b) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    rate D A g S F G t ≤ T * rate D A g S F F t +
      rate (D.join B) A g S G G t / T + sumCost A B b := by
  have ha (i) := one A B g S D hf hg hT t i (H := ∑ j, (B.amp j)^2 * b i j)
    (fun u hu => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h t ht u hu i j) (sq_nonneg _))
  unfold rate sumCost
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (ha i) (sq_nonneg (A.amp i))).trans_eq ?_
  simp only [pairedSquare,sq]
  ring

theorem pair (hf : Continuous F) (hg : Continuous G) (hT : 0 < T)
    (h : tripleBound A B g S D F G b) :
    energy D g S F G - energy (D.join A) g S F G ≤
      T * (energy D g S F F - energy (D.join A) g S F F) +
      (energy (D.join B) g S G G - energy ((D.join B).join A) g S G G) / T +
      sumCost A B b := by
  obtain ⟨h₁,e₁⟩ := integrated D A g S hf hg
  obtain ⟨h₂,e₂⟩ := integrated D A g S hf hf
  obtain ⟨h₃,e₃⟩ := integrated (D.join B) A g S hg hg
  have hm : ∀ᵐ t ∂unit, t ∈ Set.Icc (0:ℝ) 1 :=
    (show ∀ᵐ t ∂unit, t ∈ Set.Ioc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Set.Ioc_subset_Icc_self ht
  have he := integral_mono_ae h₁
    (((h₂.const_mul T).add (h₃.div_const T)).add (integrable_const (sumCost A B b)))
    (hm.mono fun _ ht => joint_rate A B g S D hf hg hT h ht)
  erw [e₁,integral_add ((h₂.const_mul T).add (h₃.div_const T)) (integrable_const _),
    integral_add (h₂.const_mul T) (h₃.div_const T),integral_const_mul,integral_div,e₂,e₃,
    integral_const,probReal_univ,one_smul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
