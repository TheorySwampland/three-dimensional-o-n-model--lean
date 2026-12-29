module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Exterior

/-! Compare the record of a fixed interior magnetic window with the true
heat response at radius one quarter of the exterior mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open Infrared (Dipole)
open Uniqueness.Rank.Radial.Wall

variable {A H : Infrared.Dipole}

theorem windows_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (b : Spacing) (ha : H.Admissible)
    (hd : 0 < δ) (hu : δ < 1) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ A : Infrared.Dipole, ∀ hp : A.Admissible, Beyond A →
      let Y := Infrared.sample hS z (reciprocal n hn) A
      mixedCov ν (Infrared.sample hS z b H) Y ≤
        C * (budget z (reciprocal n hn) hp)^δ * (D ν (width 1 n) * rms ν Y)^(1-δ) := by
  obtain ⟨E,C,hc,hh⟩ := from_windows hν hS z b ha hd hu
    (Route.free hν _ hd hu)
  refine ⟨C * (1 + E.card),by positivity,?_⟩
  filter_upwards [predict_finset hν hS z E hu] with n hn hn' A hp ho
  intro Y
  have hm := Real.rpow_nonneg (budget_nonneg z (reciprocal n hn') hp) δ
  have hb := mul_le_mul_of_nonneg_left (hn hn' _ hp ho) (mul_nonneg hc.le hm)
  have hz : 0 ≤ (D ν (width 1 n) * rms ν Y)^(1-δ) :=
    Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
  refine (hh _ hp).trans (hb.trans ?_)
  rw [← mul_assoc, mul_right_comm C (1 + _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc.le hm)) hz
  exact le_add_of_nonneg_left zero_le_one

theorem tested (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (b : Spacing) (ha : H.Admissible) (hp : A.Admissible) (ho : Beyond A)
    (hd : 0 < δ) (hu : δ < 1)
    {u : ℕ → ℕ} (hu' : ∀ i, 0 < u i) (ht : Tendsto u atTop atTop) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      let a := reciprocal (u i) (hu' i)
      let Y := Infrared.sample hS z a A
      mixedCov ν (Infrared.sample hS z b H) Y ≤
        C * ((z a).val^2)^δ * (D ν (width 1 (u i)) * rms ν Y)^(1-δ) := by
  have hm : Vanishing (fun i => reciprocal (u i) (hu' i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  obtain ⟨C,hc,hh⟩ := windows_bound hν hS z b ha hd hu
  obtain ⟨B,hb,hb'⟩ := budget_uniform hm hp
  refine ⟨C * B^δ,mul_pos hc (Real.rpow_pos_of_pos hb _),?_⟩
  filter_upwards [ht.eventually hh] with i hi
  intro a Y
  have hk := Real.rpow_le_rpow (budget_nonneg z a hp) (hb' z i) hd.le
  rw [Real.mul_rpow hb.le (sq_nonneg _)] at hk
  exact (hi (hu' i) _ hp ho).trans (mul_le_mul_of_nonneg_right
    (by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_left hk hc.le)
    (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
