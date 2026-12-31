module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical wall radii turn into independent integer boxes.
The original centers are retained exactly and the mobile points
are read in their half-open lattice cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Peak.Wall (terminal)
open Mixed (Symbol slot Table)
open Source.Lattice (siteAt)
open Stress.Fixed (Observable)
open Critical
open Equator.Quiet.Profile.Insertion (Frame)

variable {m n : ℕ} {δ R M B C D β : ℝ} {F : Frame} {z : Fin m → Site}
    {X : Observable} {x : Config 2 n} {f : Point 2 → ℝ}

open NonGaussian Stress.Fixed.Construction
open Equator.Quiet.Profile.Price (Rate)

def labels (v : Fin m → Symbol) (n : ℕ) :=
  Fin.append v (fun _ : Fin n => some 0)

def readings (F : Frame) (X : Observable) (v : Fin m → Symbol) (n : ℕ) :=
  slot F.ν F.t X ∘ labels v n

def locations (F : Frame) (z : Fin m → Site) (x : Config 2 n) :=
  Fin.append z (siteAt F ∘ x)

def word (F : Frame) (X : Observable) (v : Fin m → Symbol) (z : Fin m → Site)
    (x : Config 2 n) :=
  Transfer.productWord F.ν (readings F X v n) (locations F z x)

theorem separated {q : Fin m → ℕ} {r : Fin m → ℝ} {y : Config 2 m}
    (h : Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j))
    (hp : ∀ i, dist (F.position (z i)) (y i) ≤ exp (-F.t))
    (hq : ∀ i, (q i : ℝ) ≤ r i * exp F.t) : distant F z q := by
  intro i j hij hi
  have hd (k : Fin m) : dist (F.position (z k)) (y k) * exp F.t ≤ 1 := by
    rw [← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
    exact hp k
  have hh := dist_triangle4 (y i) (F.position (z i)) (F.position (z j)) (y j)
  rw [dist_comm (y i) (F.position _)] at hh
  have ha := mul_lt_mul_of_pos_right ((h hij).trans_le hh) (exp_pos F.t)
  have hb : 5 ≤ (q i : ℝ) := by exact_mod_cast hi
  linarith only [ha, hb, hd i, hd j, hq i, hq j, Nat.cast_nonneg (α := ℝ) (q j)]

def width (F : Frame) (δ : ℝ) (x : Config 2 n) (m : ℕ) :=
  Fin.append (fun _ : Fin m => ⌊δ/128 * terminal F.t⌋₊)
    (fun i => ⌊δ/128 * near x i * exp F.t⌋₊)

theorem placed (h : Apart δ (F.position ∘ z) x) :
    distant F (locations F z x) (width F δ x m) := by
  refine separated h.split ?_ ?_
  · intro i
    unfold locations
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left, Function.comp_apply, dist_self] using (exp_pos (-F.t)).le
    intro j
    simp only [Fin.append_right, Function.comp_apply]
    exact F.position_dist _
  intro i
  have hd : 0 < δ/128 := div_pos h.size.1 (by norm_num)
  unfold width walls
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left, Fin.append_left]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left
      (Nat.floor_le (exp_pos _).le) hd.le)
  intro j
  rw [Fin.append_right, Fin.append_right]
  exact Nat.floor_le (mul_nonneg (mul_pos hd (near_pos h.free j)).le (exp_pos _).le)

structure Tariff (F : Frame) (X : Observable) (δ C B D β : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  smooth : 0 < F.ρ
  time : 0 ≤ F.t
  rate : Rate C
  base : ∀ k, Quote C ⌊δ / 128 * terminal F.t⌋₊ (slot F.ν F.t X k) B
  mobile : Magnetic F.ν C β D

theorem Tariff.bound (h : Tariff F X δ C B D β) (v : Fin m → Symbol)
    (ha : Apart δ (F.position ∘ z) x) :
    |word F X v z x| ≤ B^m * (D * (δ/128)^(-β))^n * ∏ i, near x i ^ (-β) := by
  let L := Fin.append (fun _ : Fin m => B) (fun i => D * (δ/128 * near x i)^(-β))
  refine (grid_price h.free h.smooth h.rate (placed ha) (X := readings F X v n)
    (B := L) ?_).trans_eq ?_
  · intro i
    unfold readings labels width L
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Function.comp_apply, Fin.append_left]
      exact h.base _
    intro j
    have hj := ha.range (Fin.natAdd m j)
    simp only [walls, Fin.append_right] at hj
    simp only [Function.comp_apply, Fin.append_right]
    exact h.mobile _ h.time _ hj _
  have he (i : Fin n) : D * (δ/128 * near x i)^(-β) =
      (D * (δ/128)^(-β)) * near x i ^ (-β) := by
    rw [Real.mul_rpow (div_pos ha.size.1 (by norm_num)).le (near_pos ha.free i).le, mul_assoc]
  simp only [L, Fin.prod_univ_add, Fin.append_left, Fin.append_right, he,
    Finset.prod_mul_distrib, Fin.prod_const, mul_pow, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
