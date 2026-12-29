module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Core

/-! Common balanced translation keeps the scaled cluster bounded and
separated through all strictly earlier stages. The ancestor shift
reinstates the exact lattice position in the formal evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Module
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap shiftMap_add)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Digit.Hole (ancestor digit radius residue)

variable {q m k t : ℕ} {x : Fin q → Site} {a : Site} {K : ℝ}

local notation "b" => (width m : ℝ)

def placed (m : ℕ) (a : Site) (t : ℕ) (x : Fin q → Site) (i : Fin q) : Site :=
  ancestor m t (x i+a)

theorem placed_reconstruct (m : ℕ) (a : Site) (t : ℕ) (x : Fin q → Site) (i : Fin q) :
    (width m)^t • placed m a t x i + residue m t (x i+a) = x i+a := by
  simp only [placed,residue]
  abel

theorem placed_digit (m : ℕ) (a : Site) (t : ℕ) (x : Fin q → Site) (i : Fin q) :
    width m • placed m a (t+1) x i + digit m t (x i+a) = placed m a t x i := by
  simp only [placed,Digit.Hole.digit_eq_sub]
  abel

private theorem norm_scaled (m t : ℕ) (z : Site) :
    ‖(width m)^t • z‖ = (width m:ℝ)^t * ‖z‖ := by
  simpa only [Nat.cast_pow] using Critical.norm_site_smul (pow_pos (width_pos m) t) z

private theorem norm_half {m t : ℕ} {z : Site} (hz : z ∈ box (radius m t)) :
    ‖z‖ ≤ (width m:ℝ)^t/2 := by
  have h := congrArg (fun n : ℕ => (n:ℝ)) (Digit.Hole.width_radius m t)
  simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow] at h ⊢
  have hb := mem_box_norm.mp hz
  linarith only [h,hb]

theorem placed_norm_le (ha : a ∈ box (radius m k))
    (hX : ∀ i, ‖x i‖ ≤ K*b^k) (ht : t ≤ k) (i : Fin q) :
    ‖placed m a t x i‖ ≤ (K+2)*b^(k-t) := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos m)
  have hb₁ : 1 ≤ b := Nat.one_le_cast.mpr (width_pos m)
  have hpow : b^t*b^(k-t) = b^k := by rw [← pow_add,Nat.add_sub_of_le ht]
  have hgeom : b^t*‖placed m a t x i‖ ≤ K*b^k+b^k/2+b^t/2 := by
    rw [← norm_scaled]
    have he : (width m)^t • placed m a t x i = x i+a-residue m t (x i+a) :=
      eq_sub_of_add_eq (placed_reconstruct m a t x i)
    rw [he]
    exact (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add (hX i) (norm_half ha))) (norm_half (Digit.Hole.residue_mem ..)))
  apply le_of_mul_le_mul_left _ (pow_pos hb t)
  calc
    _ ≤ K*b^k+b^k/2+b^t/2 := hgeom
    _ ≤ (K+2)*b^k := by
      have htk := pow_le_pow_right₀ hb₁ ht
      linarith only [htk,pow_nonneg hb.le k]
    _ = _ := by rw [mul_left_comm (b^t),hpow]

theorem placed_sep (hm : 1 ≤ m) (ht : t < k) {i j : Fin q}
    (hD : b^k ≤ ‖x i-x j‖) :
    b^(k-t)/2 ≤ ‖placed m a t x i-placed m a t x j‖ := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos m)
  have hb₁ : 1 ≤ b := Nat.one_le_cast.mpr (width_pos m)
  have hb₂ : 2 ≤ b := by
    have h : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
    simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith
  have hpow : b^t*b^(k-t) = b^k := by rw [← pow_add,Nat.add_sub_of_le ht.le]
  have hl : 2*b^t ≤ b^k := calc
    _ ≤ b^(t+1) := by
      rw [pow_succ,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hb₂ (pow_nonneg hb.le _)
    _ ≤ _ := pow_le_pow_right₀ hb₁ (Nat.succ_le_of_lt ht)
  have he :
      x i-x j = (width m)^t • (placed m a t x i-placed m a t x j) +
        (residue m t (x i+a)-residue m t (x j+a)) := calc
    _ = ((width m)^t • placed m a t x i + residue m t (x i+a)) -
        ((width m)^t • placed m a t x j + residue m t (x j+a)) := by
      rw [placed_reconstruct,placed_reconstruct]
      abel
    _ = _ := by rw [smul_sub]; abel
  have hgeom : b^k ≤ b^t*‖placed m a t x i-placed m a t x j‖+b^t := calc
    _ ≤ ‖x i-x j‖ := hD
    _ ≤ _ := by
      rw [he]
      refine (norm_add_le ..).trans (add_le_add (norm_scaled ..).le ?_)
      refine (norm_sub_le ..).trans ((add_le_add
        (norm_half (Digit.Hole.residue_mem ..)) (norm_half (Digit.Hole.residue_mem ..))).trans ?_)
      exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (pow_pos hb t)
  rw [← mul_div_assoc,hpow]
  linarith only [hgeom,hl]

theorem common_placement (hm : 1 ≤ m) (hX : ∀ i, ‖x i‖ ≤ K*b^k)
    (hD : ∀ i j, i ≠ j → b^k ≤ ‖x i-x j‖) :
    ∃ a ∈ box (radius m k), (∀ i, Ready m (2*q+2) (x i+a) k) ∧
      (∀ t ≤ k, ∀ i, ‖placed m a t x i‖ ≤ (K+2)*b^(k-t)) ∧
      (∀ t < k, ∀ i j, i ≠ j → b^(k-t)/2 ≤ ‖placed m a t x i-placed m a t x j‖) := by
  obtain ⟨a,ha,hready⟩ := common hm k x
  exact ⟨a,ha,hready,fun _ ht i => placed_norm_le ha hX ht i,
    fun _ ht i j hij => placed_sep hm ht (hD i j hij)⟩

theorem placed_diameter_le (ha : a ∈ box (radius m k)) (hX : ∀ i, ‖x i‖ ≤ K*b^k)
    (ht : t ≤ k) (i j : Fin q) :
    ‖placed m a t x i-placed m a t x j‖ ≤ 2*(K+2)*b^(k-t) := calc
  _ ≤ _ := norm_sub_le ..
  _ ≤ (K+2)*b^(k-t)+(K+2)*b^(k-t) :=
    add_le_add (placed_norm_le ha hX ht i) (placed_norm_le ha hX ht j)
  _ = _ := by ring

theorem placed_ratio_le (hm : 1 ≤ m) (ha : a ∈ box (radius m k))
    (hX : ∀ i, ‖x i‖ ≤ K*b^k) (ht : t < k) (i j : Fin q) {l r : Fin q}
    (hD : b^k ≤ ‖x l-x r‖) :
    ‖placed m a t x i-placed m a t x j‖ / ‖placed m a t x l-placed m a t x r‖ ≤ 4*(K+2) := by
  have hb : 0 < b^(k-t) := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  have hs := placed_sep (a := a) hm ht hD
  have hK : 0 ≤ K+2 := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (placed_norm_le ha hX ht.le i)) hb
  apply (div_le_iff₀ ((half_pos hb).trans_le hs)).mpr
  exact (placed_diameter_le ha hX ht.le i j).trans
    ((show 2*(K+2)*b^(k-t) = (4*(K+2))*(b^(k-t)/2) by ring).le.trans
      (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hK)))

section Formal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {r : ℕ} {v : Model Q Δ m A}
  (s : Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous

private theorem linear_shift_add (u w : Site) (y : Test) :
    linear (S (u+w)) y = linear (S u) (linear (S w) y) := by
  apply Series.ext
  intro c
  rw [term_linear,term_linear,term_linear,shiftMap_add,LinearMap.comp_apply]

theorem placed_walk (i : Fin q) (y : Test) :
    linear (S (placed m a t x i)) (walk s (x i+a) t y) =
      ((posterior s)^t) (linear (S (x i+a)) y) := by
  rw [walk,shift_power,← linear_shift_add,placed_reconstruct]

theorem placed_step (i : Fin q) (y : Test) :
    posterior s (linear (S (placed m a t x i)) y) =
      linear (S (placed m a (t+1) x i))
        (posterior s (linear (S (digit m t (x i+a))) y)) := by
  rw [← placed_digit m a t x i,linear_shift_add]
  exact posterior_translate_series s _ _

end Formal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
