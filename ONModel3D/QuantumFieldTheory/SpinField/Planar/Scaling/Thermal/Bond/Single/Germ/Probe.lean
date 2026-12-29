module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization

/-! The loss of raw magnetic mass is at most a power of the mesh volume.
The second moment of the normalized exterior test is bounded along each
realizing sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open NonGaussian
open NonGaussian.Threshold (boxSum_pos boxSum_mono)

variable {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}

theorem unit_volume (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, ∀ hn : 0 < n,
      (probeUnit ν S f (reciprocal n hn)).val ^ 2 ≤ B * (n:ℝ)^3 := by
  obtain ⟨L,_,hL,_,h⟩ := Dose.mass_comparable hν hS hf
  have hc := mul_pos hL (boxSum_pos hν 0)
  refine ⟨(L * boxSum ν 0)⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [h] with n hn hnp
  have hr := (mul_le_mul_of_nonneg_left (boxSum_mono hν (Nat.zero_le n)) hL.le).trans hn.1
  rw [Dose.probeMass] at hr
  have hv := hc.trans_le hr
  have hp := pos_of_mul_pos_left hv (by positivity)
  have he : Dose.mesh n = reciprocal n hnp :=
    Subtype.ext (by simp only [Dose.mesh, reciprocal, max_eq_left (show 1 ≤ n from hnp)])
  rw [← he]
  have hq : 0 < probeNorm ν S f (Dose.mesh n) := by
    have hb : 0 ≤ probeNorm ν S f (Dose.mesh n) := by unfold probeNorm; positivity
    exact lt_of_le_of_ne hb (fun hm => by rw [← hm] at hp; norm_num at hp)
  simp only [probeUnit, dite_eq_left hq, inv_pow]
  rw [le_inv_mul_iff₀ hc,← div_eq_mul_inv,div_le_iff₀ hp,mul_comm ((n:ℝ)^3)]
  exact hr

theorem controlled (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    (A : Infrared.Dipole) :
    ∃ B > (0:ℝ), ∀ᶠ i in atTop,
      rms ν (Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A) ≤ B := by
  have ht := tendsto_pair_sq hS A h.limit
  refine ⟨‖dipole A (NonGaussian.Pairing.integrableWords_of_limit h.limit)‖ + 1,
    by positivity,?_⟩
  filter_upwards [ht.eventually_lt_const
    (show ‖dipole A (NonGaussian.Pairing.integrableWords_of_limit h.limit)‖ ^ 2 <
      (‖dipole A (NonGaussian.Pairing.integrableWords_of_limit h.limit)‖ + 1)^2 from
        pow_lt_pow_left₀ (lt_add_one _) (norm_nonneg _) (by decide))] with i hi
  exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) hi).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
