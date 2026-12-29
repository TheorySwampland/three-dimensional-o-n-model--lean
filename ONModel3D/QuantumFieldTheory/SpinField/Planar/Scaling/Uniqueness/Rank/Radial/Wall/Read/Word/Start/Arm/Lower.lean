module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Norm

/-! The positive four-point coefficient gives an exterior norm lower
bound at every fixed dyadic scale, with one common constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical Critical.Interaction QFTInfra.Foundation Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Thermal.Bond (State dipole)
open Thermal.Bond.Single (vector predicted)
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose.Recovery (candidate)
open Equator.Rigid (Measured Growth normalizedKernel)
open Equator.Law (dimension)
open Thermal.Infrared (tendsto_dipoleCov)
open Thermal.Infrared.Correlation (one value_positive smear)
open Thermal.Reheat.Reconstruction.Moment (weight_pos)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}

local notation "weight" => Thermal.Reheat.Reconstruction.Moment.weight

private theorem one_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    ∃ c > (0:ℝ), ∀ᶠ j in atTop,
      c * weight (candidate f Q) j < one Q (dimension f Q) Thermal.Infrared.Correlation.outer seed j := by
  obtain ⟨_,hLevel⟩ := Thermal.Bond.Single.Outer.level hν hS hf hw h g
  obtain ⟨_,hScl,hcf⟩ := hw.primary hν hS hf h.cluster
  obtain ⟨_,hGrowth⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hGrowth.unit hν hS hf h.cluster
  have hP : Thermal.Bond.Stationary.spinLaw Q ∈ Thermal.Reheat.family S :=
    ⟨_,_,_,Thermal.Bond.Stationary.row hν hS hf h hu⟩
  have hk := Thermal.Bond.Stationary.kernel hν hS hf h.cluster hu
  have hc := Equator.Rigid.normalized_conformal hcf
  rw [← hk] at hc
  have hi (j : ℕ) := (smear hS hP (Thermal.Bond.Stationary.spin_scales hu hScl) hc j
    (seed_windows.apart (one_le_pow₀ one_le_two)) seed_windows.shell).1
  have hf₀ := Thermal.Bond.Stationary.factor_pos hu
  rw [hk] at hi
  have hI := value_positive seed_windows hLevel hi
  rw [Thermal.Bond.Single.Outer.value_integral g (candidate f Q) seed_windows] at hI
  have hp := div_pos hI (pow_pos hf₀ 4)
  have hT := Thermal.Bond.Single.Outer.physical hν hS hf hw h g seed_windows
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [hT.eventually_const_lt (half_lt_self hp)] with j hj
  exact (lt_div_iff₀ (weight_pos _ _)).mp hj

theorem lower_seed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    ∃ c > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      c * weight (candidate f Q) j ≤ DX ν (bounded ν hS f (h.pos i)) ((2:ℝ)^j*(u i:ℝ)) := by
  obtain ⟨c,hc,hL⟩ := one_lower hν hS hf hw h g
  let M := ‖dipole Thermal.Infrared.Correlation.outer (integrableWords_of_limit h.limit)‖ + 1
  have hM : 0 < M := lt_of_le_of_lt (norm_nonneg _) (lt_add_one _)
  have hsc := (hw.primary hν hS hf h.cluster).2.1
  refine ⟨c/M,div_pos hc hM,?_⟩
  filter_upwards [hL] with j hj
  have hl := (tendsto_dipoleCov h.limit seed (Thermal.Infrared.Correlation.outer.scale (2^j))).const_mul
    (((2:ℝ)^j)^(2 * dimension f Q))
  have hm := response_norm_limit hS h hsc j
  filter_upwards [hl.eventually_const_lt hj,hm.eventually_le_const (lt_add_one _),
    h.strict.tendsto_atTop.eventually (eventually_ge_atTop 8)] with i hi hi' h8
  have hPair := response_pair_window (f := f) (Δ := dimension f Q) hν hS (h.pos i) h8 j
  have le := (real_inner_le_norm (predicted ν ((2:ℝ)^j*(u i:ℝ)) (bounded ν hS f (h.pos i)))
    (vector ν (responseWindow ν hS f (dimension f Q) (h.pos i) j))).trans
      (mul_le_mul_of_nonneg_left hi' (norm_nonneg _))
  rw [hPair] at le
  rw [div_mul_eq_mul_div,div_le_iff₀ hM]
  exact (hi.trans_le le).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
