module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Finite axis meshes and their rectangular boxes. Centers remain in
the prescribed intervals, including at truncated last mesh cells. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open Finset
open scoped BigOperators

structure Piece (W H : ℕ) where
  x : ℕ
  y : ℕ
  xW : x < W
  yH : y < H
  r : ℕ
  deriving DecidableEq

def Piece.Covers {W H : ℕ} (p : Piece W H) (z : ℕ × ℕ) : Prop :=
  z.1 ≤ p.x + p.r ∧ p.x ≤ z.1 + p.r ∧ z.2 ≤ p.y + p.r ∧ p.y ≤ z.2 + p.r

def Piece.Vertical {W H : ℕ} (p : Piece W H) : Prop :=
  0 < p.r → 8 * p.r ≤ p.x ∧ p.x + 8 * p.r < W

def Piece.Temporal {W H : ℕ} (p : Piece W H) : Prop :=
  0 < p.r → (8 * p.r ≤ p.x ∧ p.x + 8 * p.r < W) ∨ (8 * p.r ≤ p.y ∧ p.y + 8 * p.r < H)

namespace Axis

def grid (r a b : ℕ) : Finset ℕ :=
  ((range ((b-a)/r+1)).image (fun j => a + r*j)).filter (fun x => x < b)

theorem grid_mem {r a b x : ℕ} (hx : x ∈ grid r a b) : a ≤ x ∧ x < b := by
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx₁
  exact ⟨Nat.le_add_right _ _,hx₂⟩

theorem grid_cover {r a b x : ℕ} (hr : 0 < r) (ha : a ≤ x) (hb : x < b) :
    ∃ y ∈ grid r a b, y ≤ x ∧ x < y + r := by
  let j := (x-a)/r
  let y := a+r*j
  have hj : j ≤ (b-a)/r := Nat.div_le_div_right (Nat.sub_le_sub_right hb.le _)
  have h := Nat.div_add_mod (x-a) r
  have hm := Nat.mod_lt (x-a) hr
  have hY : y + (x-a)%r = x := by dsimp [y,j]; omega
  refine ⟨y,mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩,?_⟩,?_⟩ <;> omega

theorem card_grid (r a b : ℕ) : (grid r a b).card ≤ (b-a)/r+1 :=
  (card_filter_le _ _).trans (card_image_le.trans_eq (card_range _))

theorem card_grid_width {r a b C : ℕ} (hr : 0 < r) (hb : b-a ≤ C*r) : (grid r a b).card ≤ C+1 := by
  have h := Nat.div_le_div_right (c := r) hb
  rw [Nat.mul_comm C r,Nat.mul_div_right C hr] at h
  exact (card_grid r a b).trans (Nat.add_le_add_right h 1)

theorem card_grid_real {r a b N : ℕ} (hr : 0 < r) (hb : b ≤ N) (hN : r ≤ N) :
    ((grid r a b).card : ℝ) ≤ 2 * (N : ℝ) / r := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hn : ((b-a)/r : ℕ) * r ≤ N := (Nat.div_mul_le_self _ _).trans ((Nat.sub_le b a).trans hb)
  have hx : (((b-a)/r : ℕ) : ℝ) * r ≤ N := by exact_mod_cast hn
  have hN' : (r:ℝ) ≤ N := by exact_mod_cast hN
  exact (show ((grid r a b).card : ℝ) ≤ (((b-a)/r : ℕ) : ℝ)+1 by exact_mod_cast card_grid r a b).trans
    ((le_div_iff₀ hr').mpr (by linarith only [hx,hN',show ((((b-a)/r : ℕ) : ℝ)+1)*r = (((b-a)/r : ℕ) : ℝ)*r+r by rw [add_mul,one_mul]]))

def depth (N x : ℕ) : ℕ := min x (N-1-x)

theorem depth_iff {N x r : ℕ} (hx : x < N) : 8*r ≤ depth N x ↔ 8*r ≤ x ∧ x+8*r < N := by
  rw [depth,le_min_iff]
  omega

theorem level {d k : ℕ} (hd : 8 ≤ d) (h : d < 8*2^k) :
    ∃ j < k, 8*2^j ≤ d ∧ d < 16*2^j := by
  have hd₀ : d/8 ≠ 0 := by omega
  have hd₁ : d/8 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr (by simpa only [Nat.mul_comm] using h)
  let j := Nat.log 2 (d/8)
  have hlow := Nat.pow_log_le_self 2 hd₀
  have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d/8)
  refine ⟨j,Nat.log_lt_of_lt_pow hd₀ hd₁,?_⟩
  change 2^j ≤ d/8 at hlow
  change d/8 < 2^(j+1) at hhigh
  have hlo := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mp hlow
  have hhi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mp hhigh
  rw [pow_succ] at hhi
  exact ⟨by simpa only [Nat.mul_comm] using hlo,by omega⟩

end Axis

def boxCenter {W H : ℕ} {X Y : Finset ℕ}
    (hX : ∀ x ∈ X, x < W) (hY : ∀ y ∈ Y, y < H) (r : ℕ) (v : X × Y) : Piece W H :=
  ⟨v.1.val,v.2.val,hX _ v.1.property,hY _ v.2.property,r⟩

def rectangle {W H : ℕ} {X Y : Finset ℕ}
    (hX : ∀ x ∈ X, x < W) (hY : ∀ y ∈ Y, y < H) (r : ℕ) : Finset (Piece W H) :=
  (X.attach ×ˢ Y.attach).image (boxCenter hX hY r)

theorem mem_rectangle {W H : ℕ} {X Y : Finset ℕ}
    {hX : ∀ x ∈ X, x < W} {hY : ∀ y ∈ Y, y < H} {r : ℕ} {p : Piece W H}
    (h : p ∈ rectangle hX hY r) : p.x ∈ X ∧ p.y ∈ Y ∧ p.r = r := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp h
  exact ⟨x.property,y.property,rfl⟩

theorem rectangle_center {W H : ℕ} {X Y : Finset ℕ}
    (hX : ∀ x ∈ X, x < W) (hY : ∀ y ∈ Y, y < H) (r : ℕ) {a b : ℕ}
    (ha : a ∈ X) (hb : b ∈ Y) : ∃ p ∈ rectangle hX hY r, p.x = a ∧ p.y = b ∧ p.r = r := by
  let v : X × Y := (⟨a,ha⟩,⟨b,hb⟩)
  exact ⟨boxCenter hX hY r v,mem_image.mpr ⟨v,mem_product.mpr ⟨mem_attach _ _,mem_attach _ _⟩,rfl⟩,rfl,rfl,rfl⟩

theorem rectangle_covers {W H : ℕ} {X Y : Finset ℕ}
    (hX : ∀ x ∈ X, x < W) (hY : ∀ y ∈ Y, y < H) (r : ℕ) {x y : ℕ}
    (hx : ∃ a ∈ X, a ≤ x ∧ x ≤ a+r) (hy : ∃ b ∈ Y, b ≤ y ∧ y ≤ b+r) :
    ∃ p ∈ rectangle hX hY r, p.Covers (x,y) := by
  obtain ⟨a,ha,hax,hxa⟩ := hx
  obtain ⟨b,hb,hby,hyb⟩ := hy
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := rectangle_center hX hY r ha hb
  exact ⟨p,hp,by dsimp only [Piece.Covers]; omega⟩

theorem card_rectangle {W H : ℕ} {X Y : Finset ℕ}
    (hX : ∀ x ∈ X, x < W) (hY : ∀ y ∈ Y, y < H) (r : ℕ) :
    (rectangle hX hY r).card ≤ X.card * Y.card :=
  card_image_le.trans_eq (by rw [card_product,card_attach,card_attach])

def strata {W H : ℕ} (k : ℕ) (bare top : Finset (Piece W H)) (layer : ℕ → Finset (Piece W H)) :
    Finset (Piece W H) := bare ∪ (range k).biUnion layer ∪ top

theorem mem_strata {W H k : ℕ} {bare top : Finset (Piece W H)} {layer : ℕ → Finset (Piece W H)}
    {p : Piece W H} : p ∈ strata k bare top layer ↔
      (p ∈ bare ∨ ∃ j < k, p ∈ layer j) ∨ p ∈ top := by
  simp only [strata,mem_union,mem_biUnion,mem_range]

theorem card_strata {W H : ℕ} (k : ℕ) (bare top : Finset (Piece W H)) (layer : ℕ → Finset (Piece W H)) :
    ((strata k bare top layer).card : ℝ) ≤ (bare.card : ℝ) + (∑ j ∈ range k, (layer j).card : ℝ) + top.card := by
  have hc : (strata k bare top layer).card ≤ bare.card + (∑ j ∈ range k, (layer j).card) + top.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) _)
  rw [← Nat.cast_sum,← Nat.cast_add,← Nat.cast_add]
  exact_mod_cast hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
