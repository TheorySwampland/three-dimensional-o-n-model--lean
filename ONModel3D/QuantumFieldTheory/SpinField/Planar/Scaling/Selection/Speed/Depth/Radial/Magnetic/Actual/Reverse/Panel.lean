module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Interpolate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Endpoint.Center
import Mathlib.Tactic.Positivity

/-! Centering and the spatial increments of a finite predictor. -/

@[expose] public section
noncomputable section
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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

def clipped (h : N ≤ s) (t : ℕ) : Test A N →ₗ[ℝ] Test A s where
  toFun f := Spatial.clipped hc hκ hq h f t
  map_add' f g := by
    rw [← sub_neg_eq_add,Feedback.clipped_sub,← neg_one_smul ℝ g,Feedback.clipped_smul,
      neg_one_smul,sub_neg_eq_add]
  map_smul' c f := Feedback.clipped_smul hc hκ hq h f c t

def average (p : Letters A) (N s : ℕ) : Test A N →ₗ[ℝ] Test A s where
  toFun f _ := Meet.Mixing.mean p (box N) f
  map_add' f g := by
    funext y
    simp only [Meet.Mixing.mean,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by
    funext y
    simp only [Meet.Mixing.mean,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def centered (h : N ≤ s) (t : ℕ) : Test A N →ₗ[ℝ] Test A s :=
  clipped hc hκ hq h t-average (q 0) N s

def band (h : N ≤ s) (t : ℕ) : Test A N →ₗ[ℝ] Test A (s+1) :=
  clipped hc hκ hq (h.trans (Nat.le_succ s)) t -
    (lift (Nat.le_succ s)).comp (clipped hc hκ hq h t)

theorem centered_apply (h : N ≤ s) (f : Test A N) (t : ℕ) :
    centered hc hκ hq h t f =
      Spatial.clipped hc hκ hq h (fun y => f y-Meet.Mixing.mean (q 0) (box N) f) t := by
  rw [Spatial.clipped_sub_const]
  rfl

theorem band_apply (h : N ≤ s) (f : Test A N) (t : ℕ) :
    band hc hκ hq h t f =
      Spatial.clipped hc hκ hq (h.trans (Nat.le_succ s)) f t -
        lift (Nat.le_succ s) (Spatial.clipped hc hκ hq h f t) := rfl

omit [MeasurableSingletonClass A] in
theorem average_apply (p : Letters A) (s : ℕ) (f : Test A N) :
    average p N s f = Meet.Mixing.mean p (box N) f • (1 : Test A s) := by
  funext y
  simp only [average,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]

variable {k t : ℕ}

theorem average_norm (p u : Letters A) (hp : ∀ S x, 0 < entries p S x)
    (hk : 1 ≤ k) (s : ℕ) (f : Test A N) : normAt u k (average p N s f) ≤ normAt p k f := by
  have hmean : Meet.Mixing.mean p (box N) f = Spin.wordMean p N f :=
    Balance.table_integral p hp f
  refine normAt_bound u k (normAt_nonneg _ _ _) (fun y => ?_)
  change |Meet.Mixing.mean p (box N) f| ≤ _
  rw [hmean]
  exact Spin.mean_moment f hk

theorem centered_norm (ht : ∀ i < t, K.push (q i) = q (i+1))
    (h : N ≤ s) (hk : 1 ≤ k) (f : Test A N) :
    normAt (q t) k (centered hc hκ hq h t f) ≤ 2*normAt (q 0) k f := by
  rw [centered,LinearMap.sub_apply,two_mul]
  exact (normAt_sub _ hk _ _).trans (add_le_add (clipped_contract hc hκ hq hk ht h f)
    (average_norm _ _ (positive (hq 0) hκ) hk _ f))

theorem band_norm (ht : ∀ i < t, K.push (q i) = q (i+1))
    (h : N ≤ s) (hk : 1 ≤ k) (f : Test A N) :
    normAt (q t) k (band hc hκ hq h t f) ≤ 2*normAt (q 0) k f := by
  rw [band_apply,two_mul]
  refine (normAt_sub _ hk _ _).trans (add_le_add (clipped_contract hc hκ hq hk ht _ f) ?_)
  rw [normAt_lift]
  exact clipped_contract hc hκ hq hk ht h f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
