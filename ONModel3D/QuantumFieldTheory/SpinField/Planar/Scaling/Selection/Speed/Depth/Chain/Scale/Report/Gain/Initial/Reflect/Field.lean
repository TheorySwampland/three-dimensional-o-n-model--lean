module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Apply
import Mathlib.Tactic.Linarith

/-! The common group average commutes with the signed sum and
with the sum of truncated layers on the tested sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference Carrier
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_box)
open Carrier.Spin (carryWord)
open scoped Classical

variable {A : Type} [Nonempty A] (β : Group3 →* Equiv.Perm A)
    {a m n r R : ℕ}

private theorem site_sum (g : Group3) (n : ℕ) (F : Site → ℝ) :
    ∑ i ∈ box n, F (site g.1 i) = ∑ i ∈ box n, F i := by
  refine sum_bij (fun i _ => site g.1 i) (fun i hi => (site_box _ _ _).mp hi)
    (fun _ _ _ _ he => (site g.1).injective he) ?_ (fun _ _ => rfl)
  intro i hi
  obtain ⟨j, rfl⟩ := (site g.1).surjective i
  exact ⟨j, (site_box _ _ _).mpr hi, rfl⟩

theorem signed_sum_average (T : Word A m → ℝ) (hm : n + m ≤ R) :
    symmetrize β (signedSum T n : Word A R → ℝ) = signedSum (symmetrize β T) n := by
  funext x
  simp only [symmetrize, meanOf, Function.comp_apply, signedSum, ← mul_sum]
  rw [sum_comm (s := box n)]
  refine congrArg (_ * ·) (sum_congr rfl fun g _ => ?_)
  rw [← site_sum g n (fun i => T (slice i m (carryWord β g R x)))]
  exact sum_congr rfl fun i hi => congrArg T (slice_carry β g hi hm x)

theorem window_average (f : ∀ k, Word A k → ℝ) (ha : n + a ≤ R) :
    symmetrize β (windowField f a n : Word A R → ℝ) = windowField (Tier.average β f) a n := by
  have hw (v : ∀ k, Word A k → ℝ) (x : Word A R) :
      windowField v a n x = ∑ i ∈ box n, ∑ k ∈ range (a+1), v k (slice i k x) := rfl
  funext x
  symm
  calc
    _ = ∑ i ∈ box n, ∑ k ∈ range (a+1),
          (Fintype.card Group3 : ℝ)⁻¹ * ∑ g, f k (carryWord β g k (slice i k x)) := by
        simp only [hw, Tier.average_apply]
    _ = (Fintype.card Group3 : ℝ)⁻¹ * ∑ g, ∑ i ∈ box n, ∑ k ∈ range (a+1),
          f k (carryWord β g k (slice i k x)) := by
        rw [sum_comm (s := univ) (t := box n), mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, sum_comm]
    _ = _ := by
        unfold symmetrize meanOf
        refine congrArg (_ * ·) (sum_congr rfl fun g _ => ?_)
        simp only [Function.comp_apply]
        rw [hw, ← site_sum g n
          (fun i => ∑ k ∈ range (a+1), f k (slice i k (carryWord β g R x)))]
        refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => congrArg (f k) ?_
        exact (slice_carry β g hi ((Nat.add_le_add_left
          (Nat.le_of_lt_succ (mem_range.mp hk)) n).trans ha) x).symm

variable {β} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {θ D η E : ℝ} {f g : ∀ k, Word A k → ℝ}

theorem Signed.average_field (h : Signed p q m r n R D θ
    (fun x => windowField f a n x - windowField g a n x) η E)
    (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q) (hm : n + m ≤ R) (ha : a ≤ m) :
    Signed p q m r n R D θ
      (fun x => windowField (Tier.average β f) a n x - windowField (Tier.average β g) a n x)
      η (Fintype.card Group3 * E) := by
  have ht := (Nat.add_le_add_left ha n).trans hm
  have he : symmetrize β (fun x : Word A R => windowField f a n x - windowField g a n x) =
      fun x => windowField (Tier.average β f) a n x - windowField (Tier.average β g) a n x := by
    rw [← window_average β f ht, ← window_average β g ht]
    funext x
    exact meanOf_sub (f := fun j => windowField f a n ∘ carryWord β j R)
      (g := fun j => windowField g a n ∘ carryWord β j R) x
  rw [← he]
  exact h.average hp hq hm

theorem Signed.symmetrize {T : Word A m → ℝ}
    (h : Signed p q m r n R D θ (signedSum T n) η E)
    (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q) (hm : n + m ≤ R) :
    Signed p q m r n R D θ (signedSum (Reflect.symmetrize β T) n) η (Fintype.card Group3 * E) := by
  rw [← signed_sum_average β T hm]
  exact h.average hp hq hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
