module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Each positive label uses a block of a prescribed smaller side,
translated as necessary to fit inside the ambient block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad

open MeasureTheory NonGaussian
open NonGaussian.Relative (block)
open NonGaussian.Relative.Weak (State)
open NonGaussian.Bridge.Arm (labels)
open Twist.Row.Retain.Weak (Interior)

open NonGaussian.Relative (block_dist row_lower)
open NonGaussian.Relative.Weak (small small_pos cross)
open NonGaussian.Encounter (mem_cube)
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Threshold
open NonGaussian.NearLeg.Mirror (magnetic)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State} {s k m d : ℕ}
  {o x : Site} {δ b : ℝ} {X : List Site}

private def corner (o : Site) (s k : ℕ) (x : Site) : Site :=
  fun i => min (x i) (o i + (↑(2^s : ℕ) : ℤ) - (↑(2^k : ℕ) : ℤ))

private theorem cell (hk : k ≤ s) (hx : x ∈ block o s) :
    x ∈ block (corner o s k x) k ∧ block (corner o s k x) k ⊆ block o s := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hp : 0 < (2:ℕ)^k := by positivity
  constructor
  · refine mem_cube.mpr fun i => ?_
    have hi := mem_cube.mp hx i
    unfold corner
    omega
  · intro y hy
    refine mem_cube.mpr fun i => ?_
    have hi := mem_cube.mp hx i
    have hj := mem_cube.mp hy i
    unfold corner at hj
    omega

/-- At a given small scale it suffices that the distant axial value and
the absolute comparison error fit into one common allowance. -/
theorem of_margin (hν : IsFreeBoundaryState betaChi ν)
    (h : Interior ν J (block o s) δ) (hk : k ≤ s)
    (he : axial ν d + δ ≤ min 1 (small m) * (axial ν (4*2^k)/2))
    (hm : X.length ≤ m) (hx : ∀ x ∈ X, x ∈ block o s)
    (ha : X.Pairwise (Far (d + 2*2^k))) (hb : 0 ≤ b)
    (hl : b * (block o s).card ≤ boxSum ν (2^k) / 4096) :
    Bound J (block o s) X b := by
  let B := fun x => block (corner o s k x) k
  have hs (x : Site) (hx' : x ∈ X) : x ∈ B x ∧ B x ⊆ block o s :=
    cell hk (hx x hx')
  have hn : X.Nodup := ha.imp fun hxy => NearLeg.Label.far_ne (by positivity) hxy
  refine collect hn hb (B := B) (fun x hx' => (hs x hx').2) ?_ ?_
  · intro x hx'
    obtain ⟨hi,hj⟩ := hs x hx'
    have hu := row_lower hν hi
    have hv := Finset.sum_le_sum (s := B x) fun y hy => h.lower _ (hx x hx') y (hj hy)
    rw [← Finset.sum_div] at hv ⊢
    change boxSum ν (2^k) ≤ 512 * ∑ y ∈ B x, twoPoint ν (x-y) at hu
    linarith only [hl,hu,hv]
  intro f hf
  have hi (x : Site) (hx' : x ∈ X) := (hs x hx').2 (hf x hx')
  have hd (x : Site) (hx' : x ∈ X) : dist (f x) x ≤ ((2^k:ℕ):ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_two] using
      (block_dist (hs x hx').1 (hf x hx')).le
  have hlower (x : Site) (hx' : x ∈ X) :
      axial ν (4*2^k) / 2 ≤ J.pair x (f x) := by
    refine le_trans ?_ (h.lower x (hx _ hx') _ (hi _ hx'))
    refine div_le_div_of_nonneg_right (Charge.twoPoint_axis_le hν
      (Window.shell_natAbs ?_)) (by norm_num)
    rw [← dist_eq_norm,dist_comm,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num)]
    exact hd _ hx'
  have hc (x : Site) (hx' : x ∈ X) (y : Site) (hy : y ∈ X) (hne : x ≠ y)
      (a : Site) (ha' : a ∈ block o s) (hd₁ : dist a x ≤ ((2^k:ℕ):ℝ))
      (z : Site) (hz : z ∈ block o s) (hd₂ : dist z y ≤ ((2^k:ℕ):ℝ)) :
      J.pair a z ≤ J.pair x (f x) ∧ J.pair a z ≤ small m * J.pair x (f x) := by
    have : Std.Symm (Far (d + 2*2^k)) := ⟨fun _ _ => Far.symm⟩
    have ht := cross hd₁ hd₂ (ha.set_pairwise hx' hy hne)
    have hg := (h.pair a ha' z hz).trans
      ((add_le_add (magnetic hν ht) le_rfl).trans he)
    have hv := hg.trans (mul_le_mul_of_nonneg_left (hlower x hx')
      (le_min zero_le_one (small_pos m).le))
    exact ⟨hv.trans (mul_le_of_le_one_left (J.nonneg _) (min_le_left _ _)),
      hv.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (J.nonneg _))⟩
  have hz (x : Site) : dist x x ≤ ((2^k:ℕ):ℝ) := by rw [dist_self]; positivity
  refine weighted hn hm (fun _ => div_nonneg (J.nonneg _) (by norm_num))
    (fun _ _ => by ring) ?_ ?_ ?_
  · intro x hx' y hy
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    rcases eq_or_ne x y with rfl|hne
    · exact le_rfl
    exact (hc x hx' y hy hne x (hx _ hx') (hz _) _ (hi _ hy) (hd _ hy)).1
  · intro x hx' y hy hne
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact (hc x hx' y hy hne x (hx _ hx') (hz _) y (hx _ hy) (hz _)).1
  · intro x hx' y hy hne
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact (hc x hx' y hy hne _ (hi _ hx') (hd _ hx') _ (hi _ hy) (hd _ hy)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad
end
