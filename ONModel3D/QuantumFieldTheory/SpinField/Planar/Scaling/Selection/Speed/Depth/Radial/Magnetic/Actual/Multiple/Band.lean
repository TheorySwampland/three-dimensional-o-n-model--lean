module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Supply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Compare two constant panel sizes for a string of zero-order
predictions. Only the input pays a higher moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Offset (Frame Near gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u J D b h : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono Cost)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {C : ℝ} {i : ℕ}

open Reverse (band band_apply lift_lift lift_self normAt_lift normAt_sub predict predict_contract along)
open Finset
variable [Nonempty A] {e : ℝ} {L₀ t₀ : ℕ}


omit [Nonempty A] in
theorem telescope (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ i, Lower (q₀ i) κ) (hk : 1 ≤ k)
    (hn : n ≤ M) (hM : M ≤ N) (f : Test A n) (hT : 0 ≤ T)
    (h : ∀ r (hr : M ≤ r), normAt P k (band hc hκ hq (hn.trans hr) i f) ≤ T) :
    normAt P k (Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq (hn.trans hM) f i -
      lift hM (Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq hn f i)) ≤ N*T := by
  induction N, hM using Nat.le_induction with
  | base =>
    rw [lift_self,sub_self]
    exact Reverse.normAt_bound _ _ (by positivity) fun _ => by simp; positivity
  | succ N hM ih =>
    have he :
        Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq (hn.trans (Nat.le_succ_of_le hM)) f i -
          lift (Nat.le_succ_of_le hM) (Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq hn f i) =
        band hc hκ hq (hn.trans hM) i f -
          lift (Nat.le_succ N) (lift hM (Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq hn f i) -
            Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq (hn.trans hM) f i) := by
      rw [band_apply,map_sub,lift_lift,sub_sub_sub_cancel_right]
    rw [he]
    refine (normAt_sub _ hk _ _).trans ?_
    rw [normAt_lift,Nat.cast_succ,add_mul,one_mul,add_comm _ T]
    have hr := h N hM
    refine add_le_add hr ?_
    rw [← neg_sub,← neg_one_smul ℝ,Interior.norm_scale (by omega : 0 < k),abs_neg,
      abs_one,one_mul]
    exact ih

theorem band_error (hν : IsFreeBoundaryState betaChi ν) (hk : 2 ≤ k) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {q : ℕ → Letters A} {n M N i t : ℕ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
      (hn : n ≤ M) (hM : M ≤ N) {e : ℝ},
      e ≤ (Reverse.space hν).choose →
      Chain.Scale.Report.Gain.Temporal.Realized ν hc (q 0) e L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → 2*n ≤ M → i ≤ M → 4 ≤ M →
      ∀ f : Test A n,
      normAt (q i) k (Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq (hn.trans hM) f i -
        lift hM (Chain.Scale.Report.Gain.Spatial.clipped hc hκ hq hn f i)) ≤
        N*(C*exp (-(c*M))*normAt (q 0) (2*k) f) := by
  obtain ⟨C,hC,c,hc,he⟩ := (Reverse.space hν).choose_spec.2 k hk
  refine ⟨C,hC,c,hc,?_⟩
  intro q n M N i t hi hκ hq hn hM e hε hr hs ht h₂ h₁ h₄ f
  refine telescope hi hκ hq (by omega) hn hM f
    (mul_nonneg (by positivity) (normAt_nonneg ..)) fun r h => ?_
  have hp := he hi hκ hq (hn.trans h) hε hr hs ht (h₂.trans h) (h₁.trans h) (h₄.trans h) f
  exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hc.le))) hC.le)
    (normAt_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
