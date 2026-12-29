module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Observable

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Start the wall estimates at the support of the actual observation.
The radius and test vary, while the shell transfer constant stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Shell (mirror)
open scoped Topology

variable {ν : State} {ρ K A R : ℝ} {k r : ℕ} {X : Bond.Observable}

def scaleX (X : Bond.Observable) (ρ A : ℝ) (r : ℕ) : Stress.Fixed.Observable :=
  ((r:ℝ)^ρ / A) • (⇑X : Stress.Fixed.Observable)

theorem local_scaleX (hX : DependsOn X (box r : Set Site)) (ρ A : ℝ) :
    Local r (scaleX X ρ A r) := by
  have hb : IsBoundedObservable X := .of_continuous X.continuous
  exact ⟨hb.smul _,fun _ _ he => congrArg ((r:ℝ)^ρ / A * ·) (hX he)⟩

theorem bound_scaleX (hA : 0 < A) (ha : K * (r:ℝ)^ρ ≤ A)
    (hx : ∀ σ, |X σ| ≤ K) (σ : SpinConfiguration 2) :
    |scaleX X ρ A r σ| ≤ 1 := by
  rw [scaleX,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hA,one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hx σ) (by positivity)).trans ha

theorem scaleX_mirror (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hX : DependsOn X (box r : Set Site)) (hA : 0 < A) (hr : 0 < r)
    (hd : ∀ t : ℝ, r ≤ t → t ≤ R → t^ρ * DX ν X t ≤ A)
    (hk : 2*r ≤ k) (hk' : (k:ℝ) ≤ R) :
    (k:ℝ)^ρ * mirror ν (scaleX X ρ A r) k ≤ (2:ℝ)^ρ * (r:ℝ)^ρ := by
  have h₁ : (k:ℝ) ≤ 2 * ((k-1:ℕ):ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k-1))
  have ht := Real.rpow_le_rpow (Nat.cast_nonneg k) h₁ hρ.le
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at ht
  have hh := hd ((k-1:ℕ):ℝ) (by exact_mod_cast (show r ≤ k-1 by omega))
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hk')
  rw [scaleX,Shell.mirror_smul,abs_of_nonneg (by positivity),mul_left_comm,div_mul_eq_mul_div,div_le_iff₀ hA]
  have hj := mul_le_mul ht (mirror_le_DX hν X hX (by omega : r < k))
    (Shell.mirror_nonneg ..) (by positivity)
  rw [mul_assoc] at hj
  refine (mul_le_mul_of_nonneg_left
    (hj.trans (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity)).trans_eq ?_
  ring

theorem source_scaleX (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∃ U > (0:ℝ), ∀ r : ℕ, b ≤ r → ∀ X : Bond.Observable,
      DependsOn X (box r : Set Site) → ∀ K A R : ℝ, 0 < K → (∀ σ, |X σ| ≤ K) →
      K * (r:ℝ)^ρ ≤ A → (∀ t : ℝ, r ≤ t → t ≤ R → t^ρ * DX ν X t ≤ A) →
      ∀ s : ℕ, r ≤ s → (s:ℝ) ≤ R → prediction (scaleX X ρ A r) s ≤ U * ((r:ℝ)/s)^ρ := by
  obtain ⟨F,hF,hT⟩ := Shell.transfers hν Current.bounded_twist hρ.le
  obtain ⟨b,hb⟩ := eventually_atTop.mp hT
  let U := (2:ℝ)^ρ + F * (1+2^ρ)
  refine ⟨max b 2,le_max_right _ _,U,by unfold U; positivity,?_⟩
  intro r hr X hX K A R hK hx ha hd s hs hs'
  have hr₀ : 0 < r := by omega
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr₀
  have hs₀ : 0 < s := hr₀.trans_le hs
  have hs₁ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs₀
  have hA : 0 < A := (mul_pos hK (Real.rpow_pos_of_pos hr' ρ)).trans_le ha
  let Y := scaleX X ρ A r
  have hy : Local r Y := local_scaleX hX ρ A
  have hbound (t : ℕ) (ht : 0 < t) : prediction Y t ≤ 1 := by
    refine (prediction_le_integral ht hy.bounded.1 (hy.bounded.integrable _)).trans ?_
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hy.bounded.integrable (freeCube t)).abs (integrable_const _)
        (fun σ => bound_scaleX hA ha hx σ)
  rw [Real.div_rpow hr'.le hs₁.le,← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hs₁ ρ),
    mul_comm (prediction _ _)]
  by_cases hs₂ : s ≤ 2*r
  · refine (mul_le_of_le_one_right (by positivity) (hbound s hs₀)).trans ?_
    have hm := Real.rpow_le_rpow hs₁.le
      (show (s:ℝ) ≤ 2*r by exact_mod_cast hs₂) hρ.le
    rw [Real.mul_rpow (by norm_num) hr'.le] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hh := hb r ((le_max_left ..).trans hr) s (by omega) Y hy.bounded hy.depends
    ((2:ℝ)^ρ * (r:ℝ)^ρ) (by positivity) (fun k hk hk' =>
      scaleX_mirror hν hρ hX hA hr₀ hd hk ((Nat.cast_le.mpr hk').trans hs'))
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right (by positivity) (hbound r hr₀)) le_rfl) hF.le).trans ?_)
  unfold U
  rw [add_mul,mul_assoc F,add_mul 1,one_mul]
  exact le_add_of_nonneg_left (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
