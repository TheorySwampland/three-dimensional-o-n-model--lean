module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Dual
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Discard a neighborhood of every diagonal and of the center, uniformly in the lattice mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {δ : ℝ}

/-- Separation in lattice units, including the central site. -/
def Spaced (δ : ℝ) (x : Fin m → Point r) : Prop :=
  (∀ j, δ * r ≤ ‖(x j).val‖) ∧
    ∀ j k, j ≠ k → δ * r ≤ ‖(x j).val - (x k).val‖

private def target (i j : Fin m) (x : Fin m → Point r) : Site :=
  if i = j then 0 else (x j).val

private def close (δ : ℝ) (y : Site) (z : Point r) : ℝ :=
  if ‖z.val - y‖ < δ * r then 1 else 0

private theorem close_nonneg (δ : ℝ) (y : Site) (z : Point r) : 0 ≤ close δ y z := by
  unfold close
  split <;> norm_num

private theorem close_mean (hδ : 0 < δ) (hu : δ ≤ 1) (hr : 1 ≤ δ * r) (y : Site) :
    (𝔼 z : Point r, close δ y z) ≤ 27 * δ := by
  let t := ⌈δ * (r:ℝ)⌉₊
  let S := univ.filter fun z : Point r => ‖z.val-y‖ < δ*r
  have hc : S.card ≤ (box t).card := by
    refine card_le_card_of_injOn (fun z : Point r => z.val-y) (fun z hz => ?_) ?_
    · exact mem_box_norm.mpr ((mem_filter.mp hz).2.le.trans (Nat.le_ceil _))
    intro a _ b _ h
    exact Subtype.ext (sub_left_injective h)
  rw [box_card] at hc
  have hc' : (S.card : ℝ) ≤ (2 * (t:ℝ) + 1)^3 := by exact_mod_cast hc
  have ht : (t:ℝ) < δ*r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hle : 2 * (t:ℝ) + 1 ≤ (3*δ) * (2*r + 1) := by linarith only [ht,hr,hδ]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,box_card]
  simp only [close,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  refine hc'.trans ((pow_le_pow_left₀ (by positivity) hle 3).trans ?_)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by norm_num; nlinarith only [pow_le_of_le_one hδ.le hu (by decide : 3 ≠ 0)]) (by positivity)

private theorem coordinate (i : Fin m) (f : (Fin m → Point r) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 z, f (Function.update x i z) := by
  let _ : Nonempty (Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  let exchange := fun x : (Fin m → Point r) × Point r => (Function.update x.1 i x.2,x.1 i)
  have h : Function.Involutive exchange := by
    rintro ⟨x,z⟩
    simp [exchange]
  let e : Equiv.Perm ((Fin m → Point r) × Point r) := ⟨exchange,exchange,h,h⟩
  have he := Fintype.expect_equiv e (fun x => f (exchange x).1) (fun x => f x.1) fun _ => rfl
  rw [Panel.expect_pair,Panel.expect_pair (fun x : (Fin m → Point r) × Point r => f x.1)] at he
  simpa only [Fintype.expect_const] using he.symm

private theorem pair_mean (hδ : 0 < δ) (hu : δ ≤ 1) (hr : 1 ≤ δ * r) (i j : Fin m) :
    (𝔼 x : Fin m → Point r, close δ (target i j x) (x i)) ≤ 27 * δ := by
  let _ : Nonempty (Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  rw [coordinate i]
  refine (expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _)
  have ht (z : Point r) : target i j (Function.update x i z) = target i j x := by
    unfold target
    split_ifs with h
    · rfl
    rw [Function.update_of_ne (Ne.symm h)]
  simp only [ht,Function.update_self]
  exact close_mean hδ hu hr _

open Classical in
def bad (δ : ℝ) (x : Fin m → Point r) : ℝ := if Spaced δ x then 0 else 1

private theorem bad_le (δ : ℝ) (x : Fin m → Point r) :
    bad δ x ^ 2 ≤ ∑ i, ∑ j, close δ (target i j x) (x i) := by
  have h (i j) : close δ (target i j x) (x i) ≤ ∑ k, ∑ l, close δ (target k l x) (x k) :=
    (single_le_sum (f := fun l => close δ (target i l x) (x i))
      (fun _ _ => close_nonneg ..) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ l, close δ (target k l x) (x k))
        (fun k _ => sum_nonneg fun l _ => close_nonneg δ (target k l x) (x k)) (mem_univ i))
  unfold bad
  split_ifs with hs
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => close_nonneg ..
  rw [one_pow]
  by_contra! hn
  apply hs
  constructor
  · intro i
    by_contra! he
    have ht := (h i i).trans_lt hn
    simp [close,target,he] at ht
  intro i j hij
  by_contra! he
  have ht := (h i j).trans_lt hn
  simp [close,target,hij,he] at ht

theorem bad_square (hδ : 0 < δ) (hu : δ ≤ 1) (hr : 1 ≤ δ * r) (m : ℕ) :
    (𝔼 x : Fin m → Point r, bad δ x ^ 2) ≤ (m:ℝ)^2 * (27*δ) := by
  refine (expect_le_expect fun _ _ => bad_le δ _).trans ?_
  simp only [expect_sum_comm]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pair_mean hδ hu hr i j).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
end
