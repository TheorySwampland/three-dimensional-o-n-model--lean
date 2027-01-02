module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the normalized source into a bound on every old or newly attached diagram with the stated scope. Empty diagrams need no chart label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Finset Filter Network WordJet Meet Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Exterior.Measured
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}
open Meet.Resolvent (Sequence)
open QFTInfra.Foundation (Point radius)
variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Frame κ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)} {C : ℝ} {o : F.Tables} {α : Wide}

def height (F : Frame κ) (B : ℝ) := 1 + B + rate F * B

theorem height_one (F : Frame κ) (hB : 0 ≤ B) : 1 ≤ height F B :=
  (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right (mul_nonneg (rate_pos _).le hB))

theorem sized {v : Family ℕ X X} (hW : Line.Words l w v o α R p) (hw : PositiveScale l w) (k : ℕ) (hB : 0 ≤ B) :
    ∀ᶠ t in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ (a : ℤ) (z : Flow.Family)
      (t₀ : F.Tone) (y : Point 2),
      (z.1 ≠ 0 → ∃ t', Measure.Scope t₀ t' y a z (B*window w t)) →
      testNorm k 1 (Read.word o α R p t n x a z) ≤ exp (height F B*window w t) := by
  have hξ : exp (-1) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by norm_num)⟩
  obtain ⟨A,_,_,hA,_,_,_,ha⟩ := hW hξ
  choose D hd hd' using fun i => (hA i).exists_pos
  filter_upwards [hw.large,ha B,Cost.fixed hw one_pos (∑ i ∈ range (k+1), D i),
    (eventually_all_finset (range (k+1))).mpr (fun i _ => (hd' i).bound)]
    with t ht he hh hb n hn x hx a z t₀ y hz
  have hp := zero_le_one.trans ht
  by_cases h : z.1 = 0
  · rw [Read.empty o α R p t n x a h]
    exact (show testNorm k 1 1 ≤ 1 by simp [testNorm]).trans
      (Real.one_le_exp (mul_nonneg (zero_le_one.trans (height_one F hB)) hp))
  obtain ⟨u,hu⟩ := hz h
  have hs : Flow.expense F.ratio.val z.2 ≤ B*window w t := by
    have h := hu.size
    rw [Frame.size,hu.label] at h
    exact (Flow.expense_scale _ _).symm.trans_le h
  let j := Shift.stamp F (a,z)
  let L := Flow.load F.ratio.val F.cost α.val z
  have hL : 0 < L := Flow.load_pos F.ratio.property F.cost_pos _ _
  let f := exp (-1)^j.natAbs * L⁻¹
  have hf : 0 < f := mul_pos (pow_pos (Real.exp_pos _) _) (inv_pos.mpr hL)
  have h₁ : f * testNorm k 1 (Read.word o α R p t n x a z) ≤ exp (1*window w t) := by
    rw [Screen.norm_sum,mul_sum]
    refine (sum_le_sum fun i hi => ?_).trans hh
    have h₀ := he n i ((mem_range_succ_iff.mp hi).trans hn) x (a,z) hu.clock
    change _ = f * _ at h₀
    rw [← abs_of_pos hf,← abs_mul]
    refine (congrArg abs h₀.symm).trans_le ?_
    rw [← Real.norm_eq_abs]
    have h' := hb i hi
    rw [norm_one,mul_one] at h'
    exact (Table.norm_eval_le (A t i (fun _ => x)) (a,z)).trans
      ((Meet.term_bound A i (fun _ => x) t).trans
        ((mul_le_mul_of_nonneg_right h' (by positivity)).trans
          (mul_le_of_le_one_right (hd i).le (pow_le_one₀ (norm_nonneg _) hx))))
  have h₂ : f⁻¹ ≤ exp (B*window w t) * exp (rate F*(B*window w t)) := by
    have h₀ : (j.natAbs:ℝ) ≤ B*window w t := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      exact hu.clock
    unfold f
    rw [mul_inv,inv_inv,← Real.exp_natCast_mul,← Real.exp_neg,mul_neg,mul_one,neg_neg]
    exact mul_le_mul (Real.exp_le_exp.mpr h₀)
      ((loads F α z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (rate_pos F).le)))
      hL.le (Real.exp_pos _).le
  refine ((le_inv_mul_iff₀ hf).mpr h₁).trans ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,← Real.exp_add,height]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
