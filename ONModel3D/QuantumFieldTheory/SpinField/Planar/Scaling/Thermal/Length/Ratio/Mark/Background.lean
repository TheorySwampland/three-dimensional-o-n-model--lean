module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Magnetic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Exchange

/-! Uniform costs on the annulus about the distinguished site.
An ordinary pair at a sufficiently small fixed fraction of the
radius pays for the determinant term in the reverse exchange. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark

open Filter NonGaussian Bridge NearLeg
open StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (far H)
open Critical (slidingConstant slidingConstant_pos)
open Return (Active)

variable {ν : State} {C D c K Z : ℝ} {R M i j : ℕ} {x u v y : Site}

theorem outside (hu : u ∈ box (5*R/2)) :
    (R:ℝ) ≤ dist (far R) u ∧ far R - u ∈ box (8*R) := by
  have hd : ‖u‖ ≤ 5 * (R:ℝ) / 2 := by
    refine (Critical.mem_box_norm.mp hu).trans (Nat.cast_div_le.trans ?_)
    push_cast
    exact le_rfl
  have hf : dist (far R) 0 = 4 * (R:ℝ) := by
    rw [dist_zero_right,far,Pi.norm_single,Int.norm_eq_abs]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have h₁ := dist_triangle (far R) u 0
  have h₂ := dist_triangle (far R) 0 u
  rw [dist_comm 0 u] at h₂
  rw [dist_zero_right u] at h₁ h₂
  rw [Critical.mem_box_norm,← dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [hd,hf,h₁,h₂,Nat.cast_nonneg (α := ℝ) R]

theorem short_leg (hν : Active ν) (hR : 0 < R) (hu : (R:ℝ) ≤ dist x u) :
    twoPoint ν (x-u) ≤ factor * A ν R := by
  apply Window.point_near hν hR
  rw [← dist_eq_norm]
  linarith only [hu,dist_nonneg (x := x) (y := u)]

theorem one_leg {ρ : ℝ} (hν : Active ν) (hZ : 1 ≤ Z) (h : ∀ k, Control ν ρ k Z)
    (hij : i ≤ j) (hu : (↑(2^i:ℕ):ℝ) ≤ dist x u) (hv : (↑(2^j:ℕ):ℝ) ≤ dist x v) :
    H ν x u v ≤ Z * slidingConstant * A ν (2^j) * width ν ρ i := by
  have hr : (↑(2^j:ℕ):ℝ) ≤ ‖v-x‖ := by rw [← dist_eq_norm,dist_comm]; exact hv
  have ht := (Nat.cast_le (α:=ℝ)).mpr (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hij)
  rw [H,Return.Label.center hν]
  refine (h i _ _ (by rw [← dist_eq_norm,dist_comm]; simpa using hu)
    (by simpa using ht.trans hr)).trans ?_
  rw [mul_assoc Z slidingConstant]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Return.Triple.outer_density hν (by positivity) hr) (zero_le_one.trans hZ)) (hν.width_pos _ _).le

theorem density_slide (hν : Active ν) (hR : 0 < R) (hM : 0 < M) :
    (M:ℝ) * A ν (M*R) ≤ slidingConstant * A ν R := by
  have hs := Window.box_multiple hν hR hM
  rw [A,A,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hs (by positivity)) (Nat.cast_nonneg M)).trans_eq ?_
  field_simp

theorem gain (hc : 0 < c) (hd : Density D c) {L : ℝ} (hL : 0 < L) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ (β : Band) (j : ℕ), d ≤ j → (2:ℝ)^j * m β ≤ D →
      ∀ z ∈ box (6*2^(j-d)), L * A (XY.freeState β) (2^j) ≤ twoPoint (XY.freeState β) z := by
  obtain ⟨K,hK,h⟩ := Density.magnetic_lower hc hd 6
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨d,hd,hs⟩ := ((eventually_ge_atTop 4).and
    (hpow.eventually_ge_atTop (L * slidingConstant * K))).exists
  refine ⟨d,hd,fun β j hj hw z hz => ?_⟩
  have hν := Active.band β
  have hu := h β (j-d) (dyadic_mono (in_band β.property) (Nat.sub_le _ _) hw) z hz
  have hc' := slidingConstant_pos
  have he := density_slide hν (by positivity : 0 < (2:ℕ)^(j-d)) (by positivity : 0 < (2:ℕ)^d)
  rw [← pow_add,Nat.add_sub_of_le hj,Nat.cast_pow,Nat.cast_two] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
  calc
    _ = L * ((2:ℝ)^d * A (XY.freeState β) (2^j)) := mul_left_comm ..
    _ ≤ L * (slidingConstant * (K * twoPoint (XY.freeState β) z)) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hu hc'.le)) hL.le
    _ = L * slidingConstant * K * twoPoint (XY.freeState β) z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (hν.twoPoint_nonneg _)

theorem background (hν : Active ν) (hR : 0 < R) (hK : 0 < K)
    (hy : (R:ℝ) ≤ dist x y) (hu : A ν R ≤ K * twoPoint ν (x-u)) (huv : (R:ℝ) ≤ dist v u)
    (hg : factor * K * (3*factor + 1) * A ν R ≤ twoPoint ν (v-y)) :
    twoPoint ν (x-y) * (2 * twoPoint ν (v-u) + A ν R) ≤ fourPoint ν x v y u := by
  have hf := factor_pos
  have hc : twoPoint ν (x-y) ≤ factor * K * twoPoint ν (x-u) := by
    rw [mul_assoc]
    exact (short_leg hν hR hy).trans (mul_le_mul_of_nonneg_left hu hf.le)
  have hv := short_leg hν hR huv
  have ha := hν.A_pos hR
  have hx := hν.twoPoint_nonneg (x-u)
  have h : twoPoint ν (x-y) * (3 * twoPoint ν (v-u) + A ν R) ≤
      twoPoint ν (x-u) * twoPoint ν (v-y) := by
    have := hν.twoPoint_nonneg (v-u)
    calc
      _ ≤ factor * K * twoPoint ν (x-u) * ((3 * factor + 1) * A ν R) :=
        mul_le_mul hc (by linarith only [hv]) (by positivity) (by positivity)
      _ = twoPoint ν (x-u) * (factor * K * (3 * factor + 1) * A ν R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hx
  exact le_trans (by linarith only [h]) (Return.Patch.determinant hν x u v y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark
