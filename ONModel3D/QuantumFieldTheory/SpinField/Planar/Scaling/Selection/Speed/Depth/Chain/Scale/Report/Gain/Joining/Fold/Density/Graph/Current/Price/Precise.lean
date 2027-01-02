module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Allowance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fixed diagram bound is uniform in the requested accuracy. The absolute error on each elementary reading is also retained before contraction. -/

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

open Flow.Mark (Book Space)
open Reconcile.Dynamic (dual pairing)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ} (s : F.Solvable ι N r o V)
    {b : Book κ} {L L' : Space Direction →ₗ[Direction] Direction}
    {t₀ : F.Tone} {t j n M P Q m : ℕ} {x : X} {z y ξ : Point 2}
    {ν δ ε d D : ℝ} {a v : ℤ} {O : Multiset Flow.Mark.Leg → Prop}

variable {M' : ℕ} {v₀ : Family ℕ X X}

theorem allowance_precise (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hF : F.Paid N F.bound)
    (ho : Tendsto (fun t => origin (p t)) l (𝓝 (F.slice o α.width)))
    (hW : Line.Words l w v₀ o α R p) (hord : Shift.Gram.Ordinary l w o α R p k)
    (hB : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ M : ℕ, ∃ M' : ℕ, ∀ᶠ t in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 →
      ∃ H Z, H ≤ exp (C*window w t) ∧ Z ≤ w t^M ∧
        Allowance s w M k α R p t n x (B*window w t) H Z M' := by
  have h₁ := mul_nonneg (zero_le_one.trans (Limb.Match.reserve_one F)) hB
  let D := height F (Limb.Match.reserve F * B)
  have hD : 0 < D := zero_lt_one.trans_le (height_one F h₁)
  refine ⟨D,height_one F h₁,fun M => ?_⟩
  obtain ⟨ν₀,hν₀,he⟩ := expense s hw hB hD.le M
  let ν := max ν₀ (M:ℝ)
  have hν : 0 < ν := hν₀.trans_le (le_max_left ..)
  obtain ⟨m,h₀⟩ := Cost.precision hw (Cost.weight F ^ 2) (2*ν)
  have hv : 0 < 2*ν := mul_pos two_pos hν
  have hr := sized hW hw k h₁
  have hf := Shift.Gram.estimated s α hw hJ hF ho hord (allowance F * B) hD
  have hh := Shift.Gram.difference s α hw hJ hF ho hord (allowance F * B) hv hD
  refine ⟨m,?_⟩
  filter_upwards [hw.pos,hw.large,he,h₀,hr,hf,hh,Cost.refund hw M]
    with t ht hl hpay hm hu hbase hnear hrefund n hn x hx
  let W := window w t
  have hw₀ : 0 ≤ W := zero_le_one.trans hl
  have hH : 1 ≤ exp (D*W) := Real.one_le_exp (mul_nonneg hD.le hw₀)
  have hz : exp (-ν*W) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hν.le) hw₀)
  have hw' : w t^m ≤ exp (-ν*W) := by
    have hk : 1 ≤ Cost.weight F^2 := one_le_pow₀ (Cost.one F)
    refine ((le_mul_of_one_le_left (pow_pos ht m).le hk).trans hm).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [hν]) hw₀
  have hsmall : exp (-ν*W) ≤ w t^M :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (show (M:ℝ) ≤ ν from le_max_right ..)) hw₀)).trans hrefund
  refine ⟨_,_,le_rfl,hsmall,hH,⟨(Real.exp_pos _).le,hz⟩,hw',?_,?_,?_⟩
  · intro r hr'
    have hcost : 0 ≤ price s r (exp (D*W)) := by
      have hS : 0 ≤ spread s := by unfold spread; positivity
      have hR := F.ratio.property
      have hF' := zero_le_one.trans (Cost.one F)
      exact mul_nonneg hS (mul_nonneg (pow_pos hR _).le
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg hF' (by positivity))) (Real.exp_pos _).le)))
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (show ν₀ ≤ ν from le_max_left ..)) hw₀)) hcost).trans
      (hpay r hr')
  · intro a u t₀ z h
    rw [← mul_assoc] at h
    exact hu n hn x hx a u t₀ z h
  intro a ha G hG i j
  rw [← mul_assoc] at ha
  have hcost := (hnear n hn x hx a ha G (fun i j => (hG i j).trans hm)).2.2 i j
  rw [Matrix.sub_apply,show 2*ν/2 = ν by ring] at hcost
  exact ⟨(hbase n hn x hx a ha).2 i j,
    hcost.trans (le_mul_of_one_le_left (Real.exp_pos _).le hH)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
