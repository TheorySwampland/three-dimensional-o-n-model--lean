module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair.Decay

/-! The two magnetic insertions have no nonvacuum contribution below
2Δ. This provides the starting band for the spin threshold on the
actual heated component kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open NonGaussian NonGaussian.Pairing
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (emptyWord vacuum raw_inner vacuum_weight)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ p t : ℝ} {x y : Magnetic K Δ}
    {n : ℕ} {z : Config 2 n} {i : Fin 3}

variable (h : Dose.Leg.Geometry K Δ) (hv : UnitVacuum K Δ) (hs : Sphere.Separated K Δ)

include h hv hs

theorem point_zero (hp : p < 2*Δ) (hx : x ∈ Radial.Band (magneticExtension K) Δ p)
    (hu : x ∈ centered K Δ) (l : Fin 2 → Fin 2) {w : Config 2 2} (hw : Good w) :
    ⟪x,state (magneticExtension K) Δ l w⟫_ℝ = 0 := by
  obtain ⟨C,_,hC⟩ := decay h hv hs l hw
  have hl : Tendsto (fun t : ℝ => ‖x‖ * t^(2*Δ-p) * C) (𝓝[>] 0) (𝓝 0) := by
    have ht := Real.continuous_rpow_const (sub_pos.mpr hp).le
    simpa only [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero,zero_mul] using
      (((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).const_mul
        ‖x‖).mul_const C
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)] with t ht ht'
  have hr : UnitRadius t := ⟨ht,(show t < 1 from ht').le⟩
  have hb := band_estimate h.conformal h.bounded hx hr
    (remove (state (magneticExtension K) Δ l w))
  conv_lhs at hb =>
    rw [remove,inner_sub_right,real_inner_smul_right,(mem_iff.mp hu).2,mul_zero,sub_zero]
  refine (hb.trans (mul_le_mul_of_nonneg_left (hC t hr)
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hr.1.le _)))).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add hr.1]
  ring

theorem empty (hp : p < 2*Δ) (hx : x ∈ Radial.Band (magneticExtension K) Δ p)
    (hu : x ∈ centered K Δ) : x = 0 := by
  have hz : ∀ v ∈ pieces K Δ, ⟪x,v⟫_ℝ = 0 := by
    rintro _ ⟨n,l,z,hn,hw,rfl⟩
    rcases hn with rfl | rfl
    · have hl : l = emptyWord.label := by funext i; exact Fin.elim0 i
      have he : z = emptyWord.point := by funext i; exact Fin.elim0 i
      rw [hl,he]
      have hh := (mem_iff.mp hu).2
      rw [vacuum,vector_eq_state] at hh
      exact hh
    exact point_zero h hv hs hp hx hu l hw
  have he : space K Δ ≤ LinearMap.ker (innerSL ℝ x).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun v h' => hz v h')
      ((innerSL ℝ x).isClosed_ker)
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (he (mem_iff.mp hu).1)

theorem sector (hΔ : 1/2 ≤ Δ) : Spin.Sector (centered K Δ) where
  low hp hx hu := empty h hv hs (by linarith only [hp,hΔ]) hx hu
  lower _ hu hy := lower h hu hy

omit h hv hs in
theorem heated {P : FieldLaw 2} {S : LatticeFamily} (hS : IsRawField S)
    (hP : P ∈ Reheat.family S) (ht : Scales P Δ) (hΔ : 1/2 ≤ Δ)
    (hc : Conformal (Reheat.componentKernel P) Δ) :
    Spin.Sector (centered (Reheat.componentKernel P) Δ) := by
  have hg := Sphere.geometry hS hP ht (by linarith) hc
  obtain ⟨_,_,_,hr⟩ := hP
  exact sector hg (unitVacuum hg) (Sphere.separated hr hS ht) hΔ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair
end
