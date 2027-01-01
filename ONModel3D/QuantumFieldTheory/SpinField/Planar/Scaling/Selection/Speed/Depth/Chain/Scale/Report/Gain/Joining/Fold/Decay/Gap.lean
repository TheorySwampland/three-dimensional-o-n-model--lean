module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the two posterior chains in their common limiting law.
The smaller box can have exactly the same width as the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference Reverse
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open NonGaussian Real

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

def gap (h : N ≤ s) (t : ℕ) : Test A N →ₗ[ℝ] Test A s :=
  clipped hc hκ hq h t - (lift h).comp (clipped hc hκ hq le_rfl t)

theorem gap_norm {k t : ℕ} (ht : ∀ i < t, K.push (q i) = q (i+1))
    (h : N ≤ s) (hk : 1 ≤ k) (f : Test A N) :
    normAt (q t) k (gap hc hκ hq h t f) ≤ 2*normAt (q 0) k f := by
  rw [gap,LinearMap.sub_apply,LinearMap.comp_apply,two_mul]
  refine (normAt_sub _ hk _ _).trans (add_le_add (clipped_contract hc hκ hq hk ht h f) ?_)
  rw [normAt_lift]
  exact clipped_contract hc hκ hq hk ht le_rfl f

end

theorem space_low {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i L₀ : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      0 < r → ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → i ≤ N → 4 ≤ N →
      ∀ f : Test A N, ∀ B ≥ (0:ℝ), (∀ y, |f y| ≤ B) →
        normAt (q i) 2 (gap hc hκ hq h i f) ≤ C*exp (-(c*N))*B := by
  obtain ⟨η,C,c,hη,hC,hc,hsp⟩ := approximation hν
  obtain ⟨D,hD,htail⟩ := Feedback.square_tail hc
  refine ⟨η,hη,2*(C*D),by positivity,c/4,by positivity,?_⟩
  intro A _ _ _ _ r N s t i L₀ K q κ ε hK hκ hq h hr hε hreal hs hi his hs₀ f B hB hf
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  have hs' : ∀ j < i, K.push (q j) = q (j+1) := fun j hj => hs j (hj.trans_le hi)
  let X := Spatial.tower (fun j => positive (hq j) hκ) ((Hilbert.tests (q 0)).expand (box N) f) i hs'
  let Y (a : ℕ) (ha : N ≤ a) :=
    (Hilbert.tests (q i)).expand (box a) (Spatial.clipped hK hκ hq ha f i)
  have hY (a : ℕ) (ha : N ≤ a) :
      ‖X-Y a ha‖ ≤ C*D*exp (-(c/4*N))*B := by
    refine (hsp hK hκ hq ha hr f hs' hB hf hε
      (fun j hj _ => hreal.2 j (hj.trans_le hi) a (by omega))).trans ?_
    calc
      _ = C*((i:ℝ)*((1+(a:ℝ))*exp (-(c*((a:ℝ)-((a/2:ℕ):ℝ))))))*B := by ring
      _ ≤ C*(D*exp (-(c/4*a)))*B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (htail (by omega : 2*(a/2) ≤ a) (his.trans ha)) hC.le) hB
      _ ≤ C*(D*exp (-(c/4*N)))*B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by positivity)))) hD.le) hC.le) hB
      _ = _ := by ring
  have he : (Hilbert.tests (q i)).expand (box s) (gap hK hκ hq h i f) =
      Y s h-Y N le_rfl := by
    rw [gap,LinearMap.sub_apply,LinearMap.comp_apply,← Meet.Correction.expand_apply,map_sub,Meet.Correction.expand_apply,
      Meet.Correction.expand_apply]
    exact congrArg (Y s h - ·)
      ((Hilbert.tests (q i)).expand_refine (Critical.Cut.box_subset h)
        (Spatial.clipped hK hκ hq le_rfl f i)).symm
  rw [normAt_two,he]
  have he' : Y s h-Y N le_rfl = (X-Y N le_rfl)-(X-Y s h) := by
    rw [sub_sub_sub_cancel_left]
  rw [he']
  refine (norm_sub_le _ _).trans ((add_le_add (hY N le_rfl) (hY s h)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
