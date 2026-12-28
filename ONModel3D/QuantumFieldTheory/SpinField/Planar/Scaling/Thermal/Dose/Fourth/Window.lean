module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! The actual window boundary and the critical axial unit on a
finite region. The coupling can be decreased on the annular band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

open NonGaussian StatisticalMechanics.PhaseDiagram Exclusion
open NonGaussian.Threshold (twoPoint_le_axial_of_norm axial free_at_chi betaChi_pos)
open Ring.Endpoint (profile profile_nonneg spin angles)
open Ring.Lattice (graph graph_le)

local notation "μ" => XY.freeState betaChi

def amplitude (t : ℝ) (n : ℕ) := Real.sqrt (axial μ ⌊t * n⌋₊)

def ratio (t : ℝ) (n : ℕ) :=
  (7^3 / amplitude t n) * (7^3 / amplitude 1 n) * axial μ ⌊(1:ℝ)/4*n⌋₊

theorem amplitude_pos (t : ℝ) (n : ℕ) : 0 < amplitude t n :=
  Real.sqrt_pos.mpr (free_axial_pos betaChi_pos _)

variable {Λ : Finset Site} {K R n : ℕ} {b t : ℝ}

theorem profile_sum (Λ : Finset Site) (ht : 0 < t) (hn : 0 < n)
    (hs : 2 ≤ ⌊t * n⌋₊) :
    (∑ x, profile Λ t n x) ≤ 7^3 / amplitude t n := by
  let D := (sites t n).subtype (fun x => x ∈ Λ)
  let r := ⌊t * n⌋₊
  have hr : (2:ℝ) ≤ r := by exact_mod_cast hs
  have hl : t * n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hsize : D.card ≤ (box (3*r)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => Critical.mem_box_norm.mpr ?_)
      Subtype.val_injective.injOn
    have hh := (mem_sites.mp (Finset.mem_subtype.mp hx)).2
    push_cast
    linarith
  have hd : (D.card:ℝ) ≤ (7 * (t*n))^3 := by
    refine (Nat.cast_le.mpr hsize).trans ?_
    rw [Pressure.box_card]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have hf : (r:ℝ) ≤ t*n := Nat.floor_le (by positivity)
    linarith
  rw [← Finset.sum_subset (Finset.subset_univ D)]
  · have hv : (∑ x ∈ D, profile Λ t n x) = (D.card:ℝ) / unit t n := by
      calc
        _ = ∑ _x ∈ D, (unit t n)⁻¹ := Finset.sum_congr rfl fun x hx => by
          rw [profile,ite_eq_left (Finset.mem_subtype.mp hx)]
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    rw [hv]
    refine (div_le_div_of_nonneg_right hd (unit_pos ht hn).le).trans_eq ?_
    change (7 * (t*n))^3 / ((t*n)^3 * amplitude t n) = _
    rw [mul_pow,← div_div,mul_div_cancel_right₀ _ (by positivity)]
  intro x _ hx
  rw [profile,ite_eq_right (mt Finset.mem_subtype.mpr hx)]

theorem separated (ht : t ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ betaChi) (K R : ℕ)
    (x y : ↥Λ) (hx : profile Λ t n x ≠ 0) (hy : profile Λ 1 n y ≠ 0) :
    Bridge.response (graph Λ K R hb) 1 x y ≤ axial μ ⌊(1:ℝ)/4*n⌋₊ := by
  have hi : x.val ∈ sites t n := by
    by_contra h
    exact hx (ite_eq_right h)
  have ho : y.val ∈ sites 1 n := by
    by_contra h
    exact hy (ite_eq_right h)
  refine le_trans ?_ ((Bridge.response_le_twoPoint free_at_chi le_rfl x y).trans
    (twoPoint_le_axial_of_norm free_at_chi ?_))
  · rw [Bridge.response_one,Bridge.response_one,XY.fourier_eq,XY.fourier_eq]
    exact XY.comparison _ (graph Λ K R hb).nonneg (graph_le Λ K R hb hb') 1 _ 1
  refine (Nat.floor_le (show 0 ≤ (1:ℝ)/4*n by positivity)).trans ?_
  linarith only [(mem_sites.mp hi).2,(mem_sites.mp ho).1,norm_sub_norm_le y.val x.val,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)]

theorem finite (K R : ℕ) (hb : 0 ≤ b) (hb' : b ≤ betaChi)
    (ht : 0 < t) (ht' : t ≤ 1/8)
    (hs : 2 ≤ ⌊t * n⌋₊) (hn : 2 ≤ n)
    (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) :
    pairing (spin Λ) (angles (graph Λ K R hb)) t n ≤ 24 * ratio t n ^ 4 := by
  have hp : 0 < n := by omega
  have hc : 0 ≤ axial μ ⌊(1:ℝ)/4*n⌋₊ := (free_axial_pos betaChi_pos _).le
  have hu := profile_nonneg Λ ht hp
  have hv := profile_nonneg Λ zero_lt_one hp
  have hx := profile_sum Λ ht hp hs
  have hy := profile_sum Λ zero_lt_one hp (by simpa using hn)
  rw [Ring.Endpoint.pairing_eq _ hi ho]
  refine (mixed _ hu hv 4 hc (separated ht' hb hb' K R)).trans ?_
  rw [show ((4:ℕ).factorial:ℝ) = 24 by norm_num [Nat.factorial]]
  have hu' := Finset.sum_nonneg (s := Finset.univ) fun x _ => hu x
  have hv' := Finset.sum_nonneg (s := Finset.univ) fun x _ => hv x
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hu' hv') hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul hx hy hv' (hu'.trans hx)) hc) 4) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
end
