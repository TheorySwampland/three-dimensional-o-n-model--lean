module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder
import Mathlib.Tactic.NormNum

/-! Hölder bounds on the finite feedback and its tests along an actual report history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset Reference
open Meet.Reading (record positive project)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

private theorem mean_holder {Ω : Type} [Fintype Ω] (q : Law Ω) {r u : ℝ}
    (hru : r.HolderConjugate u) (F G : Ω → ℝ) :
    |q.mean (fun x => F x * G x)| ≤ (q.mean (fun x => |F x| ^ r)) ^ (1 / r) *
      (q.mean (fun x => |G x| ^ u)) ^ (1 / u) := by
  let f (x : Ω) := q.mass x * |F x| ^ r
  let g (x : Ω) := q.mass x * |G x| ^ u
  have hf (x : Ω) : 0 ≤ f x := mul_nonneg (q.positive x).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hg (x : Ω) : 0 ≤ g x := mul_nonneg (q.positive x).le (Real.rpow_nonneg (abs_nonneg _) _)
  have h := StatisticalMechanics.Stiffness.Geometry.holder_split (s := (univ : Finset Ω))
    (one_div_pos.mpr hru.pos) (one_div_pos.mpr hru.symm.pos)
    (by simpa only [one_div] using hru.inv_add_inv_eq_one) (fun x _ => hf x) (fun x _ => hg x)
  refine (q.abs_mean_le _).trans (le_of_eq_of_le ?_ h)
  refine sum_congr rfl fun x _ => ?_
  unfold f g
  rw [Real.mul_rpow (q.positive x).le (Real.rpow_nonneg (abs_nonneg _) _),
    Real.mul_rpow (q.positive x).le (Real.rpow_nonneg (abs_nonneg _) _)]
  simp only [abs_mul, one_div, Real.rpow_rpow_inv (abs_nonneg (F x)) hru.ne_zero,
    Real.rpow_rpow_inv (abs_nonneg (G x)) hru.symm.ne_zero]
  rw [mul_mul_mul_comm, ← Real.rpow_add (q.positive x), hru.inv_add_inv_eq_one, Real.rpow_one]

theorem feedback_holder {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
    (q : Law Ω) (K : Ω → Law Γ) {r u : ℝ} (hru : r.HolderConjugate u) (G F : Ω → ℝ) :
    |Meet.Coefficient.feedback q K G F| ≤ 2 * (q.mean (fun x => |F x| ^ r)) ^ (1 / r) *
      (q.mean (fun x => |G x| ^ u)) ^ (1 / u) := by
  let U := fun x => (K x).mean (fun y => (q.posterior K y).mean F)
  have hU : q.mean (fun x => |U x| ^ r) ≤ q.mean (fun x => |F x| ^ r) :=
    pre_rpow q K F hru.lt.le
  let a := (q.mean (fun x => |F x| ^ r)) ^ (1 / r)
  let b := (q.mean (fun x => |G x| ^ u)) ^ (1 / u)
  have hb : 0 ≤ b := Real.rpow_nonneg (q.mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have ha : (q.mean (fun x => |U x| ^ r)) ^ (1 / r) ≤ a :=
    Real.rpow_le_rpow (q.mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hU
      (one_div_nonneg.mpr hru.pos.le)
  rw [Variation.covariance]
  change |q.mean (fun x => F x * G x) - q.mean (fun x => U x * G x)| ≤ _
  calc
    _ ≤ |q.mean (fun x => F x * G x)| + |q.mean (fun x => U x * G x)| := abs_sub _ _
    _ ≤ a * b + (q.mean (fun x => |U x| ^ r)) ^ (1 / r) * b :=
      add_le_add (mean_holder q hru F G) (mean_holder q hru U G)
    _ ≤ a * b + a * b := add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hb)
    _ = _ := by rw [two_mul, add_mul]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N s t : ℕ} {K : Channel (width m) A} {p : Letters A} {q : ℕ → Letters A} {κ : ℝ}

theorem pairing_holder (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (hs : ∀ j < t, K.push (q j) = q (j+1))
    (i : ℕ) (hi : i ≤ t) {r u : ℝ} (hru : r.HolderConjugate u)
    (hf : mixtureMoment (record p (q 0) (box N)) r f ≤ 1) (G : Word A (Tree.combine s m) → ℝ) :
    let P := table (q i) (positive (hq i) hκ) (box (Tree.combine s m))
    |pairing hc (positive (hq i) hκ) s (Spatial.clipped hc hκ hq h f i) G| ≤
      4 * (P.mean (fun x => |G x| ^ u)) ^ (1 / u) := by
  intro P
  let hV := Critical.Cut.box_subset (Tree.le_combine s m)
  let hK := Meet.Terminal.support hc s
  let X := Spatial.clipped hc hκ hq h f i
  let F := fun x => X (project hV x)
  have hl := rpow_lift_le_two (p := p) (positive (hq 0) hκ) (Critical.Cut.box_subset h) hf
  have hX := Variation.propagate hκ hq hV hK (fun x => f (project (Critical.Cut.box_subset h) x))
    hru.lt.le hs hl i hi
  have hF : P.mean (fun x => |F x| ^ r) ≤ 2 :=
    (rpow_lift (positive (hq i) hκ) hV X r).trans_le hX
  have hr₁ : 1 / r ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hru.lt.le).trans_eq one_div_one
  have hn : (P.mean (fun x => |F x| ^ r)) ^ (1 / r) ≤ 2 := calc
    _ ≤ (2 : ℝ) ^ (1 / r) :=
      Real.rpow_le_rpow (P.mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hF
        (one_div_nonneg.mpr hru.pos.le)
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hr₁
    _ = _ := Real.rpow_one _
  have hg : 0 ≤ (P.mean (fun x => |G x| ^ u)) ^ (1 / u) :=
    Real.rpow_nonneg (P.mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  change |Meet.Coefficient.feedback P (kernel hK) G F| ≤ _
  exact (feedback_holder P (kernel hK) hru G F).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn zero_le_two) hg).trans_eq (by norm_num))

theorem pairing_moment (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (hs : ∀ j < t, K.push (q j) = q (j+1))
    (i : ℕ) (hi : i ≤ t) {k : ℕ} (hk : 2 ≤ k)
    (hf : mixtureMoment (record p (q 0) (box N)) (Real.conjExponent (k : ℝ)) f ≤ 1)
    (G : Word A (Tree.combine s m) → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hG : (table (q i) (positive (hq i) hκ) (box (Tree.combine s m))).mean
      (fun x => |G x| ^ k) ≤ E ^ k) :
    |pairing hc (positive (hq i) hκ) s (Spatial.clipped hc hκ hq h f i) G| ≤ 4 * E := by
  have hk' : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have hru := (Real.HolderConjugate.conjExponent hk').symm
  let P := table (q i) (positive (hq i) hκ) (box (Tree.combine s m))
  have hF := pairing_holder hc hκ hq h f hs i hi hru hf G
  simp only [Real.rpow_natCast] at hF
  have hroot : (P.mean (fun x => |G x| ^ k)) ^ (1 / (k : ℝ)) ≤ E := by
    rw [one_div]
    exact (Real.rpow_le_rpow (P.mean_nonneg fun _ => pow_nonneg (abs_nonneg _) _) hG
      (inv_nonneg.mpr hru.symm.pos.le)).trans_eq (Real.pow_rpow_inv_natCast hE (by omega))
  exact hF.trans (mul_le_mul_of_nonneg_left hroot (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
