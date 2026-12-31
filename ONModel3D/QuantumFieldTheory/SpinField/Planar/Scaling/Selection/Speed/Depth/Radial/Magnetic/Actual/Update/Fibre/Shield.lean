module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Separate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation on a single empty ring controls every mixed power
needed for cancellation of the exterior tilt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset UniqueCFT.Report
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Letter (Word)
open scoped Classical

variable {X Y : Type} [Fintype X] {m n N d k : ℕ} {b : X → Y}
    {p : Law (Word X N)} {h : box n ⊆ box N} {ε M ρ : ℝ}
    {A B f : Word X N → ℝ}

theorem mixed_shield (hs : Shield p b m h ε) (hk : 0 < k)
    (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k) (hM : 1 ≤ M)
    (hA : ∀ x, |A x| ≤ M) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) A)
    (hB : ∀ x, |B x| ≤ M) (hb : Exterior b n B)
    (hf : ∀ x, |f x| ≤ M) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) f) :
    Mixed p (terminal b) d k (2*M^(d+1)*ρ) A B f := by
  intro i j hij
  have hm := zero_lt_one.trans_le hM
  refine (hs.cov hk hρ hε (show 0 < M^(i+1) by positivity)
    (F := fun y => f y*A y^i) ?_ ?_ (show 0 < M^j by positivity)
    (H := fun y => B y^j) ?_ ?_).mono ?_
  · intro x
    rw [abs_mul,abs_pow,pow_succ']
    exact mul_le_mul (hf x) (pow_le_pow_left₀ (abs_nonneg _) (hA x) i) (by positivity) hm.le
  · intro x y e
    exact congrArg₂ (· * ·) (hr x y e) (congrArg (· ^ i) (ha x y e))
  · intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) j
  · intro x y e a
    exact congrArg (· ^ j) (hb x y e a)
  rw [mul_left_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hM (by omega)) zero_le_two) hρ

theorem cancel_shield (hs : Shield p b m h ε) (hk : 0 < k)
    (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k) (hM : 1 ≤ M)
    (hA : ∀ x, |A x| ≤ M) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) A)
    (hB : ∀ x, |B x| ≤ M) (hb : Exterior b n B)
    (hf : ∀ x, |f x| ≤ M) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) f) (d : ℕ) :
    Moment p k (cost d*M^(d+1)*(2*M^(d+1)*ρ))
      (response p (terminal b) d (A+B) f - response p (terminal b) d A f) := by
  refine cancel hk hM hA hB hf ?_ (mixed_shield hs hk hρ hε hM hA ha hB hb hf hr)
  exact mixed_shield hs hk hρ hε hM hA ha hB hb
    (fun x => by rw [Pi.one_apply,abs_one]; exact hM) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
