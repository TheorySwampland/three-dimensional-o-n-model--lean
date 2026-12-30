module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Row

/-! Sums of the axial correlation over a spaced row of sites. The power
law is used up to the correlation length and the exponential decay
beyond it. One constant works for all rows and all spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Pinch

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
open Critical NonGaussian NonGaussian.Threshold StatisticalMechanics.PhaseDiagram Finset

variable {β : ℝ} {ν : Scaling.Collision.State} {s n : ℕ} {p B : ℝ}

private def zeta (p : ℝ) : ℝ := ∑' j : ℕ, ((j+1 : ℕ) : ℝ) ^ (-p)

private theorem zeta_summable (hp : 1 < p) :
    Summable (fun j : ℕ => ((j+1 : ℕ) : ℝ) ^ (-p)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (neg_lt_neg hp))

private theorem one_le_zeta (hp : 1 < p) : 1 ≤ zeta p := by
  refine le_trans (by simp) ((zeta_summable hp).le_tsum 0 fun j _ => ?_)
  positivity

private theorem near (hν : Row β ν) (hp : 1 < p) (hB : 0 ≤ B)
    (h : ∀ j, 1 ≤ j → j ≤ n → axial ν (j*s) ≤ B * (j:ℝ)^(-p) * axial ν s) :
    rowSum ν s n ≤ B * zeta p * axial ν s := by
  have hs : rowSum ν s n ≤ ∑ j ∈ range n, B * ((j+1 : ℕ) : ℝ)^(-p) * axial ν s :=
    sum_le_sum fun j hj => h (j+1) (by omega) (mem_range.mp hj)
  refine hs.trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((zeta_summable hp).sum_le_tsum _ fun j _ => by positivity) hB) (hν.axial_nonneg s)

private theorem geometric {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∑ i ∈ range k, Real.exp (-x) ^ i ≤ 1 + 1/x := by
  have hq : Real.exp (-x) ≤ (1+x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp x])
  have hg := geom_sum_mul_neg (Real.exp (-x)) k
  have hu : x/(1+x) ≤ 1 - Real.exp (-x) := by
    have he : x/(1+x) = 1 - (1+x)⁻¹ := by field_simp; ring
    rw [he]
    linarith only [hq]
  have hs : 0 ≤ ∑ i ∈ range k, Real.exp (-x) ^ i := sum_nonneg fun _ _ => by positivity
  have hh : (∑ i ∈ range k, Real.exp (-x) ^ i) * (x/(1+x)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hu hs).trans ?_
    rw [hg]
    linarith only [pow_pos (Real.exp_pos (-x)) k]
  rw [show 1+1/x = 1/(x/(1+x)) by field_simp; ring,le_div_iff₀ (by positivity)]
  exact hh

private theorem beyond (hν : Row β ν) (hp : 1 < p) (hB : 1 ≤ B)
    {J : ℕ} (hJ : 1 ≤ J) (hx : 0 < (s:ℝ) * Thermal.m β) (hJ' : 1/((s:ℝ) * Thermal.m β) ≤ 2*J)
    (h : ∀ j, 1 ≤ j → j ≤ J → axial ν (j*s) ≤ B * (j:ℝ)^(-p) * axial ν s) :
    rowSum ν s n ≤ B * (zeta p + 3) * axial ν s := by
  have hJ₀ : 1 ≤ (J:ℝ) := Nat.one_le_cast.mpr hJ
  have ha := hν.axial_nonneg s
  have hm : rowSum ν s n ≤ rowSum ν s (J+n) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n J))
      (fun _ _ _ => hν.axial_nonneg _)
  refine hm.trans ?_
  rw [rowSum,sum_range_add]
  have h₁ := near hν hp (zero_le_one.trans hB) h
  have h₂ (i : ℕ) : axial ν ((J+i+1)*s) ≤
      Real.exp (-((s:ℝ) * Thermal.m β)) ^ i * axial ν (J*s) := by
    have he := axial_add_le_exp (Length.in_band hν.band) (J*s) ((i+1)*s)
    rw [← hν.state,show J*s+(i+1)*s = (J+i+1)*s by ring] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (hν.axial_nonneg _))
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    push_cast
    nlinarith only [hx]
  have h₃ : (∑ i ∈ range n, axial ν ((J+i+1)*s)) ≤ (3*J) * axial ν (J*s) := by
    refine (sum_le_sum fun i _ => h₂ i).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ((geometric hx n).trans ?_) (hν.axial_nonneg _)
    linarith only [hJ',hJ₀]
  have h₄ : (3*J) * axial ν (J*s) ≤ 3*B*axial ν s := by
    have hj := h J hJ le_rfl
    have hu : (J:ℝ) * (J:ℝ)^(-p) ≤ 1 := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg J) (by linarith only [hp])]
      exact Real.rpow_le_one_of_one_le_of_nonpos hJ₀ (by linarith only [hp])
    have hv := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 3*(J:ℝ))
    have hw := mul_le_mul_of_nonneg_right hu (mul_nonneg (by linarith : 0 ≤ 3*B) ha)
    linarith only [hv,hw]
  refine (add_le_add h₁ (h₃.trans h₄)).trans_eq ?_
  ring

/-- One constant for the row sums at all temperatures of the band. -/
theorem rows (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : Scaling.Collision.State), Row β ν → Rows ν C := by
  obtain ⟨α,B,hα,_,hB,hr⟩ := Infrared.Panel.White.Power.rows_of_current ht
  have hp : 1 < 1+α := by linarith only [hα]
  have hz := one_le_zeta hp
  have hK : 0 < B * (zeta (1+α) + 3) := by positivity
  refine ⟨B * (zeta (1+α) + 3) * pointDecayConstant,mul_pos hK pointDecayConstant_pos,?_⟩
  intro β ν hν s hs n
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hm := m_nonneg (Length.in_band hν.band)
  have hstep (N : ℕ) (hN : ((N*s : ℕ) : ℝ) * Thermal.m β ≤ 1) (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
      axial ν (j*s) ≤ B * (j:ℝ)^(-(1+α)) * axial ν s := by
    have h := (hr β hν.band (N*s) hN).magnetic s (j*s) hs (Nat.le_mul_of_pos_left s hj)
      (Nat.mul_le_mul_right s hjN)
    have hq : 0 < axial ν (j*s) := hν.state ▸ free_axial_pos (Length.in_band hν.band).1 _
    have hj₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
    rw [← hν.state,Nat.cast_mul,mul_div_cancel_right₀ _ hs₀.ne',← mul_div_assoc,
      le_div_iff₀ hq] at h
    rw [Real.rpow_neg hj₀.le,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hj₀ _),
      mul_comm]
    exact h
  have ha := hν.axial_nonneg s
  have key : rowSum ν s n ≤ B * (zeta (1+α) + 3) * axial ν s := by
    by_cases h : ((n*s : ℕ) : ℝ) * Thermal.m β ≤ 1
    · refine (near hν hp (zero_le_one.trans hB) (hstep n h)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) ha)
    have hm' : 0 < Thermal.m β := lt_of_le_of_ne hm fun h₀ => h (by rw [← h₀,mul_zero]; exact zero_le_one)
    let x := (s:ℝ) * Thermal.m β
    have hx : 0 < x := mul_pos hs₀ hm'
    let J := ⌊1/x⌋₊
    have hJ : (J:ℝ) ≤ 1/x := Nat.floor_le (by positivity)
    have hJ' : 1/x < J+1 := Nat.lt_floor_add_one _
    rcases Nat.eq_zero_or_pos J with h₀ | h₀
    · refine beyond hν hp hB le_rfl hx (by
        rw [h₀,Nat.cast_zero,zero_add] at hJ'
        rw [Nat.cast_one]
        change 1/x ≤ 2*1
        linarith only [hJ']) ?_
      intro j h₁ h₂
      obtain rfl : j = 1 := le_antisymm h₂ h₁
      simpa using le_mul_of_one_le_left ha hB
    · have h₁ : 1 ≤ (J:ℝ) := Nat.one_le_cast.mpr h₀
      refine beyond hν hp hB h₀ hx (by linarith) (hstep J ?_)
      rw [Nat.cast_mul,mul_assoc]
      exact (le_div_iff₀ hx).mp hJ
  refine key.trans ?_
  rw [mul_assoc _ pointDecayConstant,boxDensity,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hν.axial_upper hs) hK.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Pinch
end
