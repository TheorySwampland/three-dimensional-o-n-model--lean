module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Probe

/-! Convert the finite comparison into a power bound in the true thermal
projection, permitting any fixed interior observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable Dipole)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


variable {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {A H : Dipole}

def loss (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    (X : Observable) (A : Dipole) (δ : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ i in atTop,
    let z := probeUnit ν S f
    let a := reciprocal (u i) (h.pos i)
    let Y := Infrared.sample hS z a A
    mixedCov ν X Y ≤ C * ((z a).val^2)^δ * (D ν (width 1 (u i)) * rms ν Y)^(1-δ)

theorem volume_cost (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q)
    (A : Dipole) (hd : 0 < δ) (hu : δ < 1) {X : Observable}
    (hX : loss hS h X A δ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      let Y := Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A
      mixedCov ν X Y ≤ C * (u i:ℝ)^(3*δ) * D ν (width 1 (u i))^(1-δ) := by
  obtain ⟨C,hc,hh⟩ := hX
  obtain ⟨B,hb,hb'⟩ := unit_volume hν hS hf
  obtain ⟨K,hk,hk'⟩ := controlled hS h A
  refine ⟨C * B^δ * K^(1-δ),by positivity,?_⟩
  filter_upwards [hh,h.strict.tendsto_atTop.eventually hb',hk'] with i hi hi' hj
  have hq := Real.rpow_le_rpow (sq_nonneg _) (hi' (h.pos i)) hd.le
  have hd' : 0 ≤ D ν (width 1 (u i)) := norm_nonneg _
  have hn : 0 ≤ rms ν (Infrared.sample hS (probeUnit ν S f)
      (reciprocal (u i) (h.pos i)) A) := norm_nonneg _
  have hm := Real.rpow_le_rpow (mul_nonneg hd' hn)
    (mul_le_mul_of_nonneg_left hj hd') (sub_nonneg.mpr hu.le)
  rw [Real.mul_rpow hb.le (by positivity),← Real.rpow_natCast_mul (Nat.cast_nonneg (u i))] at hq
  rw [Real.mul_rpow hd' hk.le] at hm
  refine hi.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hq hc.le) hm
    (Real.rpow_nonneg (mul_nonneg hd' hn) _) (by positivity)).trans_eq ?_)
  norm_num
  ring

theorem magnetic_loss (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Uniqueness.Realizes ν S f u Q) (b : Spacing)
    (ha : H.Admissible) (hp : A.Admissible) (ho : Beyond A)
    (hd : 0 < δ) (hu : δ < 1) :
    loss hS h (Infrared.sample hS (probeUnit ν S f) b H) A δ :=
  tested hν hS _ b ha hp ho hd hu h.pos h.strict.tendsto_atTop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
