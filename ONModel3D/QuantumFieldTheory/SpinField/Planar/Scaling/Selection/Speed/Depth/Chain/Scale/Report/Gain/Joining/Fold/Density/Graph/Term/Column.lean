module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear
import Mathlib.Tactic.Ring

/-! Both signs of the measured physical column have a common exponential price on any fixed logarithmic time window. The estimate holds uniformly on the entire unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Meet Network Selection.Path Selection.Path.Series Move
open PowerSeries (coeff)
open WordJet (Direction)
open Meet.Resolvent (Sequence)
open scoped Classical Topology

variable {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ} {v : Family ℕ X X} {d : ℕ → X}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {U : Family ℕ X (X →L[ℝ] (ι → ℝ))}

open Real (exp)
open Resolve (Both branch)
local notation "Y₀" => ι → ℝ
local notation "Z₀" => Period.projected w J R (ContinuousLinearMap.id ℝ (ι → ℝ)) U

theorem recorded_column (hm : ∀ k, Lag.Clock.Motion l w J k R d v)
    (hf : Period.Forward l w J R v)
    (hu : BoundedCoeff l U) (ht : Translates l w d U (fun t => U (t+1))) :
    ∃ A : Family ℕ X (Both (X →L[ℝ] (ι → ℝ))), BoundedCoeff l A ∧
      Shift.Encoded (exp (-1)) (Z₀) A := by
  have he (up : Bool) := (Period.projected_frame hm hf hu ht
    (ContinuousLinearMap.id ℝ (Y₀)) up).left
  have hρ : exp (-1) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos one_pos)⟩
  obtain ⟨A,_,h,_,ha,_⟩ := Shift.signed (D := Z₀) (H := Z₀) (hm 1).positive hρ
    ((he true).refl (v := v)) ((he false).refl (v := v))
  exact ⟨A,ha,h⟩

theorem column_bound {A : Family ℕ X (Both (X →L[ℝ] (ι → ℝ)))}
    (he : Shift.Encoded (exp (-1)) (Z₀) A) (s n : ℕ) (x y : X)
    (a : ℤ) (ha : (a.natAbs:ℝ) ≤ Meet.Weight.threshold w J s)
    (i : ι) (hy : ‖y‖ ≤ 1) :
    |Density.Phase.column R U a s n (fun _ => x) y i| ≤
      exp (a.natAbs:ℝ) * ‖A s n (fun _ => x)‖ := by
  have h := he s n (fun _ => x) a
  rw [Period.projected,ite_eq_left ha] at h
  have h₁ : outer_response (ContinuousLinearMap.id ℝ (ι → ℝ)) (Density.Phase.column R U a)
      s n (fun _ => x) = Density.Phase.column R U a s n (fun _ => x) :=
    Period.exact_diagonal (identity_ok.after _) s n x
  rw [h₁,← Real.exp_natCast_mul,mul_neg_one,Real.exp_neg] at h
  rw [← inv_mul_le_iff₀ (Real.exp_pos _)]
  have h₂ : branch a (A s n (fun _ => x)) y i =
      (exp (a.natAbs:ℝ))⁻¹ * Density.Phase.column R U a s n (fun _ => x) y i := by
    rw [h]
    rfl
  rw [← abs_of_pos (inv_pos.mpr (Real.exp_pos (a.natAbs:ℝ))),← abs_mul,← h₂,
    ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans (((branch a (A s n (fun _ => x))).le_opNorm y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (Resolve.branch_bound _ _)))

theorem columns (hm : ∀ k, Lag.Clock.Motion l w J k R d v)
    (hf : Period.Forward l w J R v)
    (hu : BoundedCoeff l U) (ht : Translates l w d U (fun t => U (t+1)))
    (k : ℕ) (B : ℝ) :
    ∀ᶠ s in l, ∀ n ≤ k, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ a : ℤ, (a.natAbs:ℝ) ≤ B * window w s → ∀ i,
      |Density.Phase.column R U a s n (fun _ => x) y i| ≤
        exp ((B+1) * window w s) := by
  obtain ⟨A,hA,he⟩ := recorded_column hm hf hu ht
  have hw := (hm 1).positive
  have hJ := (hm 1).common
  obtain ⟨b,hb⟩ := exists_nat_ge B
  refine (eventually_all_finite (Set.finite_Iic k)).mpr fun n _ => ?_
  obtain ⟨M,hM,h⟩ := (hA n).exists_pos
  filter_upwards [hw.large,(Contact.room hw hJ.nonneg hJ.room).graphs b,h.bound,
    (Real.tendsto_exp_atTop.comp hw.window_top).eventually_ge_atTop M]
    with s hs hf' hd hv x y hx hy a ha i
  have ha' := ha.trans ((mul_le_mul_of_nonneg_right hb (zero_le_one.trans hs)).trans hf')
  have hu' := (term_bound A n (fun _ => x) s).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg x) hx))
  rw [norm_one,mul_one] at hd
  rw [add_mul,one_mul,Real.exp_add]
  exact (column_bound he s n x y a ha' i hy).trans
    (mul_le_mul (Real.exp_le_exp.mpr ha) (hu'.trans (hd.trans hv)) (norm_nonneg _)
      (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
