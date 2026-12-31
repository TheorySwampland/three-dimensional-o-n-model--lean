module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Separate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The response of a local test to a local tilt changes very little
when only the inner output records are retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Letter (Word)
open scoped Classical

variable {X Y I : Type} [Fintype X] {m n N d k : ℕ} {b : X → Y}
    {p : Law (Word X N)} {h : box n ⊆ box N} {ε M D ρ : ℝ}
    {A f : Word X N → ℝ} {v : Word X N → I}

theorem near_inner (hs : Shield p b m h ε)
    (ht : Sees (terminal b) v) (hi : Sees v (innerOutput b h))
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hM : 0 < M) (hD : 0 < D)
    (hA : ∀ x, |A x| ≤ M) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) A)
    (hf : ∀ x, |f x| ≤ D) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) f) :
    Near p (terminal b) v k d M D (2*ρ) A A f f := by
  intro i _
  let g := fun x => f x*A x^i
  have hg (x) : |g x| ≤ D*M^i := by
    unfold g
    rw [abs_mul,abs_pow]
    exact mul_le_mul (hf x) (pow_le_pow_left₀ (abs_nonneg _) (hA x) i) (by positivity) hD.le
  have hu : ReadsOn (fun j : ↥(box N) => j.val ∈ box m) g := by
    intro x y hxy
    unfold g
    rw [hr x y hxy,ha x y hxy]
  refine ((hs.localize hk hρ hε (by positivity) hg hu ht hi).mono (le_of_eq (by ring))).dom ?_
  intro x
  rw [raw_coeff,raw_coeff,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))

theorem localize (hs : Shield p b m h ε)
    (ht : Sees (terminal b) v) (hi : Sees v (innerOutput b h))
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^(2^d*k))
    (hM : 0 < M) (hD : 0 < D)
    (hA : ∀ x, |A x| ≤ M) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) A)
    (hf : ∀ x, |f x| ≤ D) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) f) :
    Moment p k (loss d*(2*ρ)*D*M^d)
      (fun x => response p (terminal b) d A f x - response p v d A f x) := by
  refine continuity hk (by positivity) (Moment.uniform _ _ hM.le hA)
    (Moment.uniform _ _ hM.le hA) (Moment.uniform _ _ hD.le hf) ?_
    (near_inner hs ht hi (by positivity) hρ hε hM hD hA ha hf hr)
  exact near_inner hs ht hi (by positivity) hρ hε hM zero_lt_one hA ha
    (fun _ => by simp) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
