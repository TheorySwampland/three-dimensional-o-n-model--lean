module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Leg

/-! The ordinary and same-sign two-point readings in the homogeneous
field. In particular the field-free two-point function and the square
of the magnetization differ from the two field readings by at most the
appropriate transverse cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt level mean_level continuous_tilt)
open FixedCenter.Large.Temperature (two ferro reading_mono mean_inner_eq)
open Stiffness.Slab (fieldKernel torusKernel)
open Average.Rotor (X Y continuous_X continuous_Y)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {h : ℝ}

theorem free_le_field (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (x : Site) :
    twoPoint ν x ≤ twoPoint (state h) x := by
  have hb := state_of_free hν
  have he := stationary_eq_isotropic_of_zero betaChi_pos hb.zero hb.stationary hb.gibbs
  have ht := ((continuous_spinTwoPoint 2 x).tendsto _).comp
    (Kernel.removal (by decide) betaChi_pos hb.zero (ExternalField.unit 0))
  rw [twoPoint_eq ν, he]
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)]
    with k hk hkh
  refine le_of_tendsto_of_tendsto' (two_limit hk x) (two_limit hh x) fun L => ?_
  rw [two,two,mean_inner_eq _ _ _ (a := 1) (by decide),mean_inner_eq _ _ _ (a := 1) (by decide)]
  refine reading_mono (fun e => ?_) (fun e => ?_) _
  · cases e
    · exact betaChi_pos.le
    · exact (show 0 < k from hk).le
  · cases e
    · exact le_rfl
    · exact (show k < h from hkh).le

/-- The product of equal-sign unit charges. -/
def same (h : ℝ) (x : Site) : ℝ :=
  ∫ σ, Probe.charge 0 1 [0,x] σ ∂(state h).toMeasure

theorem same_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => LeeYang.mean (tilt betaChi (project L) 0 h)
      (Probe.charge (N := 2) 0 1 [0,project L x])) atTop (𝓝 (same h x)) := by
  simp only [same,Probe.charge_pair]
  exact reading_limit hh x (fun a b => a.val 0 * b.val 0 - a.val 1 * b.val 1)
    (((continuous_X 0).mul (continuous_X x)).sub ((continuous_Y 0).mul (continuous_Y x)))

theorem same_bounds (hh : 0 < h) (x : Site) :
    0 ≤ same h x ∧ same h x ≤ magnet h ^ 2 := by
  constructor
  · refine ge_of_tendsto' (same_limit hh x) fun L => ?_
    rw [← rotor_spin L hh.le]
    exact (rotor L hh.le).spin_charge_nonneg _
  · refine le_of_tendsto_of_tendsto' (same_limit hh x)
      ((Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0).pow 2)
      fun L => ?_
    let R := rotor L hh.le
    have ht := Probe.charge_le (i := 0) (by decide) R.admits_spin
      R.spin_charge_nonneg 0 [project L x]
    unfold R at ht
    rw [rotor_spin, Probe.charge_single, mean_level, mean_level, ← sq] at ht
    exact ht

theorem field_eq (h : ℝ) (x : Site) :
    twoPoint (state h) x = same h x + 2 * fieldKernel (N := 2) betaChi 0 1 h x := by
  have he : Average.Rotor.bond 0 x = fun σ =>
      Probe.charge 0 1 [0,x] σ + 2 * (Y 0 σ * Y x σ) := by
    funext σ
    rw [Average.Rotor.bond_eq, Probe.charge_pair]
    unfold X Y
    ring
  have hc := Average.continuous_charges (N := 2) 0 1 [0,x]
  have hd := ((continuous_Y 0).fun_mul (continuous_Y x)).const_mul 2
  change (∫ σ, Average.Rotor.bond 0 x σ ∂(state h).toMeasure) = _
  rw [he,integral_add (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hd.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul]
  rfl

theorem field_bounds (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (x : Site) :
    twoPoint ν x - magnet h ^ 2 ≤ 2 * fieldKernel (N := 2) betaChi 0 1 h x ∧
    twoPoint (state h) x ≤ twoPoint ν x + magnet h ^ 2 ∧
    magnet h ^ 2 - twoPoint ν x ≤ same h x := by
  have he := field_eq h x
  have ht := (same_bounds hh x).2
  have hk := kernel_le_free hν hh x
  refine ⟨?_,?_,?_⟩
  · linarith only [he,ht,free_le_field hν hh x]
  · linarith only [he,ht,hk]
  · linarith only [he,hk,field_lower hh x]

theorem mixed_lower (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (x : Site)
    (hsmall : 4 * magnet h ^ 2 ≤ twoPoint ν x) :
    harmonic h * twoPoint ν x ≤ 8 * magnet h * mixed h x := by
  have hm := magnet_pos hh
  have hu := harmonic_pos hh
  have ht := (mul_le_mul_of_nonneg_left (free_le_field hν hh x) hu.le).trans
    (field_comparison hh x).1
  have he := mul_le_mul_of_nonneg_left (leg_bounds hh x).2 (mul_nonneg zero_le_two hm.le)
  linarith only [ht,he,mul_le_mul_of_nonneg_left hsmall hu.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
