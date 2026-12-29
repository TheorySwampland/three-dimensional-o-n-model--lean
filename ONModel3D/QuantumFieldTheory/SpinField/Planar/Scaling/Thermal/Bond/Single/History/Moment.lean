module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Exterior moments at a bond record

A record up to the physical radius controls all the smaller walls.
The selected free cube fits inside the ball of radius one sixteenth
of the separation. The record height cancels when changing units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Displacement.Posterior
open StatisticalMechanics (integral_updateLaw resample continuous_resample)

variable {ν : State} {ρ K R : ℝ}

private theorem unit_read (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    (hR : 0 < R) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    resample betaChi Λ (Unit.U ν 0) σ / D ν R =
      K * R^ρ * gibbsAverage Λ (normalize ν ρ K R) σ := by
  have hv := D_pos hν R
  have hp := Real.rpow_pos_of_pos hR ρ
  simp only [gibbsAverage, normalize, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    integral_updateLaw]
  field_simp

private theorem undo {m N r : ℕ} {C A L : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hc : Costs r C A)
    (hr : r ≤ m) (hn : 0 < N) (hK : 0 < K) (hL : 0 < L) (hρ : 0 < ρ)
    (hR : 0 < R) (hu : R ≤ 2*N) {t : ℝ} (ht : 2*(m:ℝ) < t)
    (hX : Local r (normalize ν ρ K R))
    (hm : normMoment m 6 (Displacement.Report.wall m (normalize ν ρ K R)) ≤
      L * (((r:ℝ)/N)^ρ)^6) :
    (∫ σ, |resample betaChi (ball t) (Unit.U ν 0) σ / D ν R|^6 ∂ν.toMeasure) ≤
      (C*L) * (K * (2*(r:ℝ))^ρ)^6 := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hC := hc.pos
  have h₁ := (transfer hν hc hr ht (hX.mono hr)).trans
    (mul_le_mul_of_nonneg_left hm hC.le)
  have h₂ : R * ((r:ℝ)/N) ≤ 2*r := by
    rw [← mul_div_assoc,div_le_iff₀ hn']
    exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg r)).trans_eq (by ring)
  have he (σ) : |resample betaChi (ball t) (Unit.U ν 0) σ / D ν R|^6 =
      (K * R^ρ)^6 * |gibbsAverage (ball t) (normalize ν ρ K R) σ|^6 := by
    rw [unit_read (ρ := ρ) hν hK hR,abs_mul,abs_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos hR ρ)),mul_pow]
  simp_rw [he]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h₂ hρ.le) hK.le) 6)
        (mul_nonneg hC.le hL.le))
  rw [Real.mul_rpow hR.le (by positivity)]
  exact le_of_eq (by ring)

theorem sixth (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hr : ρ < 3) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (1:ℝ) ≤ K * (width 1 n)^ρ * D ν (width 1 n) →
      (∀ t : ℝ, 1 ≤ t → t ≤ width 1 n →
        t^ρ * D ν t ≤ K * (width 1 n)^ρ * D ν (width 1 n)) →
      (∫ σ, |resample betaChi (ball ((n:ℝ)/16)) (Unit.U ν 0) σ /
        D ν (width 1 n)|^6 ∂ν.toMeasure) ≤ C := by
  obtain ⟨r,C,A,K₀,hc,hK₀,hsource⟩ := costs hν hρ
  obtain ⟨L,hL,hwall⟩ := wall_moment hc hρ hr hK₀
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hwall
  have hr' : 0 < r := by have := hc.lower; omega
  have hC := hc.pos
  refine ⟨(C*L) * (K * (2*(r:ℝ))^ρ)^6, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4*(N₀+1))] with n hn ha ht
  let N := n/4
  have hN : N₀ ≤ N := by unfold N; omega
  have hn' : 0 < N := by unfold N; omega
  have h₁ : 4*(N:ℝ) ≤ n := by exact_mod_cast (show 4*N ≤ n by unfold N; omega)
  have h₂ : (n:ℝ) ≤ 8*N := by exact_mod_cast (show n ≤ 8*N by unfold N; omega)
  have h₃ : (N:ℝ) ≤ width 1 n := by unfold width; linarith
  obtain ⟨hX,hx,hp⟩ := hsource _ K ha ht
  obtain ⟨m,hm,hm',hw⟩ := hN₀ N hN _ hX hx fun s hs hs' =>
    hp s hs ((Nat.cast_le.mpr hs').trans h₃)
  have hm₁ : 64*(m:ℝ) ≤ N := by exact_mod_cast hm'
  have hnp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn'
  exact undo hν hc hm hn' hK hL hρ (hnp.trans_le h₃) (by unfold width; linarith)
    (by linarith only [h₁,hm₁,hnp]) hX hw

theorem fourth (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hr : ρ < 3) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (1:ℝ) ≤ K * (width 1 n)^ρ * D ν (width 1 n) →
      (∀ t : ℝ, 1 ≤ t → t ≤ width 1 n →
        t^ρ * D ν t ≤ K * (width 1 n)^ρ * D ν (width 1 n)) →
      (∫ σ, |resample betaChi (ball ((n:ℝ)/16)) (Unit.U ν 0) σ /
        D ν (width 1 n)|^4 ∂ν.toMeasure) ≤ C := by
  obtain ⟨C,hC,h⟩ := sixth hν hρ hr hK
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [h] with n hn h₁ h₂
  let Y := fun σ => resample betaChi (ball ((n:ℝ)/16)) (Unit.U ν 0) σ / D ν (width 1 n)
  have hy : Continuous Y := (continuous_resample _ _ _).div_const _
  have hi (k : ℕ) : Integrable (fun σ => |Y σ|^k) ν.toMeasure :=
    (hy.abs.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : |Y σ|^4 ≤ 1 + |Y σ|^6 := by
    rcases le_total |Y σ| 1 with h' | h'
    · exact (pow_le_one₀ (abs_nonneg _) h').trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h' (by decide : 4 ≤ 6)).trans (le_add_of_nonneg_left zero_le_one)
  refine (integral_mono (hi 4) ((integrable_const (1:ℝ)).add (hi 6)) he).trans ?_
  rw [integral_add' (integrable_const _) (hi 6),integral_const,probReal_univ,one_smul]
  exact add_le_add_right (hn h₁ h₂) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
