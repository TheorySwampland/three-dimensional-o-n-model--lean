module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A common estimate for all dual response orders gives a single
small bound on the change of the full reverse defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Actual.Update (average)
open Actual.Update.Power (update)
open Actual.Update.Clip (order length)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (input span)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp)
variable {i : ℕ}

def excess (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (S : ℕ → ℕ) (j : ℕ) (V : Time → Layers A)
    (F : ∀ s : Time, Reverse.Row A (S s.1)) (s : Time) :=
  rowError hc hκ hq (S := S) V F s - (terms hc hκ hq S j s (pair (S := S) V F s)).2

set_option maxHeartbeats 1000000 in
omit [Nonempty A] in
theorem total (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ s, Lower (q s) κ) (V H : Time → Layers A)
    (F : ∀ s : Time, Reverse.Row A (S s.1)) (s : Time) (ht : K.push (q s) = q (after s))
    (hk : 2 ≤ k) (hF : Update.Dual.Priced (q (after s)) k a 1 (F (after s)))
    (hb : (length j:ℝ)*2*y s.1^(n+1) ≤ y s.1^n)
    (he : ∀ i ∈ range (length j+1), Change hc hκ hq V H k a i (length j) (S s.1) (n+1) s (y s.1)) :
    Cost (q s) (order (length j) k) (fee a (length j)) (y s.1^n)
      (excess hc hκ hq S j H F s - excess hc hκ hq S j V F s) := by
  let p := positive (hq s) hκ
  let z := positive (hq (after s)) hκ
  let φ (W : Time → Layers A) (i : ℕ) := (update hc p z (S s.1) i (pair (S := S) W F s)).2
  have h₀ : excess hc hκ hq S j H F s - excess hc hκ hq S j V F s =
      ∑ i ∈ range (length j), (φ V i - φ H i) := by
    rw [excess,excess,defect hc hκ hq H F s ht j,defect hc hκ hq V F s ht j,length_eq,
      sum_sub_distrib]
    dsimp only [φ,p,z]
    abel
  rw [h₀]
  constructor
  · rw [LinearMap.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    cases i with
    | zero =>
      simp only [φ,pair,update,LinearMap.sub_apply,LinearMap.add_apply,Update.Dual.reading_one,
        add_zero]
      have he : Update.posterior hc p (S s.1) 0 (V s) 1 =
          Update.posterior hc p (S s.1) 0 (H s) 1 := by
        rw [Update.posterior_zero,Update.posterior_zero]
      exact sub_eq_zero.mpr (congrArg (F (after s)) he)
    | succ i => rw [LinearMap.sub_apply,show φ V (i+1) 1 = 0 from Update.Power.update_zero ..,
        show φ H (i+1) 1 = 0 from Update.Power.update_zero ..,sub_zero]
  intro r hr f
  rw [LinearMap.sum_apply]
  let R := (1+(r:ℝ))^fee a (length j)
  let T := Reverse.normAt (q s) (order (length j) k) f
  have hT : 0 ≤ T := Reverse.normAt_nonneg ..
  have hR : 0 ≤ R := by unfold R; positivity
  have hA := Update.Clip.raise (Update.Power.average_priced z (S s.1) (by omega : 0 < k))
    zero_le_one le_rfl (Nat.zero_le a) le_rfl
  have h (i : ℕ) (hi : i ∈ range (length j)) :
      |(φ V i - φ H i) (Reverse.lift hr f)| ≤ 2*(y s.1^(n+1)*R*T) := by
    have h₁ := he i (range_mono (Nat.le_succ _) hi) _ hF r hr f
    have h₂ := he (i+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi))) _ hA r hr f
    unfold φ
    simp only [update,pair,add_sub_add_comm]
    rw [LinearMap.add_apply,two_mul]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hR) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
