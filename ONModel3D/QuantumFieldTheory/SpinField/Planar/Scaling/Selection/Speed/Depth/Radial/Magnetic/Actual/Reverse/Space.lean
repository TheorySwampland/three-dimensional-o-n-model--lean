module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial increments are exponentially small beyond the initial
support and the number of predictions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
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

private theorem space_low {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i L₀ : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → 2*N ≤ s → i ≤ s → 4 ≤ s →
      ∀ f : Test A N, ∀ B ≥ (0:ℝ), (∀ y, |f y| ≤ B) →
        normAt (q i) 2 (band hc hκ hq h i f) ≤ C*exp (-(c*s))*B := by
  obtain ⟨η,C,c,hη,hC,hc,hsp⟩ := Spatial.approximation hν
  obtain ⟨D,hD,htail⟩ := Feedback.square_tail hc
  refine ⟨η,hη,2*(C*D),by positivity,c/4,by positivity,?_⟩
  intro A _ _ _ _ r N s t i L₀ K q κ ε hK hκ hq h hε hreal hs hi hn his hs₀ f B hB hf
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  have hs' : ∀ j < i, K.push (q j) = q (j+1) := fun j hj => hs j (hj.trans_le hi)
  let X := Spatial.tower (fun j => positive (hq j) hκ) ((Hilbert.tests (q 0)).expand (box N) f) i hs'
  let Y (a : ℕ) (ha : N ≤ a) :=
    (Hilbert.tests (q i)).expand (box a) (Spatial.clipped hK hκ hq ha f i)
  have hY (a : ℕ) (ha : s ≤ a) :
      ‖X-Y a (h.trans ha)‖ ≤ C*D*exp (-(c/4*s))*B := by
    refine (hsp hK hκ hq (h.trans ha) f hs' hB hf hε
      (fun j hj _ => hreal.2 j (hj.trans_le hi) a (by omega))).trans ?_
    calc
      _ = C*((i:ℝ)*((1+(a:ℝ))*exp (-(c*((a:ℝ)-N)))))*B := by ring
      _ ≤ C*(D*exp (-(c/4*a)))*B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (htail (hn.trans ha) (his.trans ha)) hC.le) hB
      _ ≤ C*(D*exp (-(c/4*s)))*B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by positivity)))) hD.le) hC.le) hB
      _ = _ := by ring
  have he : (Hilbert.tests (q i)).expand (box (s+1)) (band hK hκ hq h i f) =
      Y (s+1) (by omega)-Y s h := by
    rw [band_apply,← Meet.Correction.expand_apply,map_sub,Meet.Correction.expand_apply,
      Meet.Correction.expand_apply]
    exact congrArg (Y (s+1) (by omega) - ·)
      ((Hilbert.tests (q i)).expand_refine (Critical.Cut.box_subset (Nat.le_succ s))
        (Spatial.clipped hK hκ hq h f i)).symm
  rw [normAt_two,he]
  have he' : Y (s+1) (by omega)-Y s h = (X-Y s h)-(X-Y (s+1) (by omega)) := by
    rw [sub_sub_sub_cancel_left]
  rw [he']
  refine (norm_sub_le _ _).trans ((add_le_add (hY s le_rfl) (hY _ (Nat.le_succ s))).trans_eq ?_)
  ring

theorem space {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i L₀ : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → 2*N ≤ s → i ≤ s → 4 ≤ s →
      ∀ f : Test A N, normAt (q i) k (band hc hκ hq h i f) ≤
        C*exp (-(c*s))*normAt (q 0) (2*k) f := by
  obtain ⟨η,hη,C,hC,c,hc,h⟩ := space_low hν
  refine ⟨η,hη,fun k hk => ⟨C+2,by positivity,c/(2*k),by positivity,?_⟩⟩
  intro A _ _ _ _ r N s t i L₀ K q κ ε hK hκ hq hN hε hreal hs hi hn his h4 f
  have hstep : ∀ j < i, K.push (q j) = q (j+1) := fun j hj => hs j (hj.trans_le hi)
  exact interpolate hk hC.le (band hK hκ hq hN i) (fun _ hk' => band_norm hK hκ hq hstep hN hk')
    (h hK hκ hq hN hε hreal hs hi hn his h4) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
