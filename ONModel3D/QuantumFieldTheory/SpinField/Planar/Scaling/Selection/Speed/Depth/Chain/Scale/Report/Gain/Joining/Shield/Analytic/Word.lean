module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the physical assignments only over subsets of the activated support. Thus the exponential factor depends on the number of used sites, independently of the ambient box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

open Translation (Tilt)
open Activation.Record (wordSlope wordCharge)

variable {A : Type} [MeasurableSpace A] {T : Tilt A}
    {R D : ℝ} (hT : T.Disk R D) (hs : s ≤ R)
    {Y W U : Finset Site}

variable [Fintype A]

def letterRate (A : Type) [Fintype A] (D : ℝ) := 2*max 1 ((Fintype.card A : ℝ)*D)

theorem letterRate_one (A : Type) [Fintype A] (D : ℝ) : 1 ≤ letterRate A D :=
  one_le_mul_of_one_le_of_one_le one_le_two (le_max_left ..)

include hT hs in
theorem assigned (Y : Finset Site) (v : (↥Y → A) → ℝ → E)
    (hv : ∀ w, Admits s C (v w)) :
    Admits s (((Fintype.card A:ℝ)*D)^Y.card * C)
      (fun t => ∑ w, wordCharge (wordSlope T t) Y w • v w t) := by
  have he (w : ↥Y → A) : Admits s (D^Y.card*C)
      (fun t => wordCharge (wordSlope T t) Y w • v w t) := by
    obtain ⟨ha,hb,hr⟩ := word hT hs w
    exact (hv w).smul ha hb hr
  have h := Admits.sum (s := s) univ (v := fun w t =>
    wordCharge (wordSlope T t) Y w • v w t) (b := fun _ => D^Y.card*C) (fun w _ => he w)
  refine h.mono le_rfl (le_of_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,
    mul_pow,mul_assoc]

include hT hs in
theorem family (U W : Finset Site) (v : ∀ Y : Finset Site, (↥Y → A) → ℝ → E)
    (hC : 0 ≤ C) (hv : ∀ Y ⊆ W, ∀ w, Admits s C (v Y w)) :
    Admits s (letterRate A D ^ W.card * C)
      (fun t => ∑ Y ∈ (U ∩ W).powerset, ∑ w, wordCharge (wordSlope T t) Y w • v Y w t) := by
  let R := max 1 ((Fintype.card A:ℝ)*D)
  have hR : 1 ≤ R := le_max_left ..
  let S := (U ∩ W).powerset
  have hb (Y : Finset Site) (hy : Y ∈ S) : Y ⊆ W :=
    (mem_powerset.mp hy).trans inter_subset_right
  have ht := hT.price
  refine (Admits.sum S (v := fun Y t => ∑ w, wordCharge (wordSlope T t) Y w • v Y w t)
    (b := fun _ => R ^ W.card * C) (fun Y hy =>
      (assigned hT hs Y (v Y) (hv Y (hb Y hy))).mono le_rfl
        (mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (by positivity) (le_max_right ..) _).trans
            (pow_le_pow_right₀ hR (card_le_card (hb Y hy)))) hC))).mono le_rfl ?_
  rw [sum_const,nsmul_eq_mul,letterRate,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) hC)
  rw [show S.card = 2^(U ∩ W).card from card_powerset _,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ one_le_two (card_le_card inter_subset_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
