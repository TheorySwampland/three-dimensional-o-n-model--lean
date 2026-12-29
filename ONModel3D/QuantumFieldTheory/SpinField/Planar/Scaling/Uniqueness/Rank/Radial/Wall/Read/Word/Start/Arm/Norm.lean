module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Trial

/-! Dilation preserves the norm of the outer magnetic test after
the two physical scaling weights are included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical Critical.Interaction QFTInfra.Foundation Filter MeasureTheory
open Thermal.Bond (State Magnetic dipole dipole_memLp)
open Thermal.Bond.Single (Pulse vector action)
open NonGaussian.Pairing (integrableWords_of_limit)
open Thermal.Infrared (Dipole)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ : ℝ}

theorem dipole_norm_scale (hs : Scales Q Δ) (hQ : Collision.HasProducts Q)
    (A : Dipole) (r : Spacing) :
    ‖r.val^(2*Δ) • dipole (A.scale r.val) hQ‖ = ‖dipole A hQ‖ := by
  let X : Pulse := ⟨A,0,1⟩
  have hx : X.value hQ = dipole A hQ := by
    apply Lp.ext
    filter_upwards [X.value_ae hQ,(dipole_memLp A hQ).coeFn_toLp] with ω hω hy
    rw [hω]
    simpa only [X,one_mul,sub_zero,dipole] using hy.symm
  have he : (X.scale Δ 0 r).value hQ = r.val^(2*Δ) • dipole (A.scale r.val) hQ := by
    apply Lp.ext
    filter_upwards [(X.scale Δ 0 r).value_ae hQ,
      Lp.coeFn_smul (r.val^(2*Δ)) (dipole (A.scale r.val) hQ),
      (dipole_memLp (A.scale r.val) hQ).coeFn_toLp] with ω h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,Thermal.Bond.Single.Outer.scale_read]
    change _ = _ • ((dipole_memLp (A.scale r.val) hQ).toLp _ : Magnetic Q) ω
    rw [h₃]
    simp only [Pulse.scale,X,neg_zero,Real.rpow_zero,one_mul,sub_zero,smul_eq_mul]
  rw [← he,X.scale_value hQ Δ 0 r hs,neg_zero,Real.rpow_zero,one_smul,LinearIsometry.norm_map,hx]

theorem response_norm_limit (hS : IsRawField S) (h : Realizes ν S f u Q)
    (hs : Scales Q Δ) (j : ℕ) :
    Tendsto (fun i => ‖vector ν (responseWindow ν hS f Δ (h.pos i) j)‖) atTop
      (𝓝 ‖dipole Thermal.Infrared.Correlation.outer (integrableWords_of_limit h.limit)‖) := by
  let r : Spacing := ⟨(2:ℝ)^j,pow_pos zero_lt_two j⟩
  let A := Thermal.Infrared.Correlation.outer.scale r.val
  let hQ := integrableWords_of_limit h.limit
  have hl := ((Thermal.Bond.tendsto_pair_sq hS A h.limit).sqrt).const_mul (r.val^(2*Δ))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hl
  have he : r.val^(2*Δ) * ‖dipole A hQ‖ = ‖dipole Thermal.Infrared.Correlation.outer hQ‖ := by
    rw [← norm_smul_of_nonneg (Real.rpow_nonneg r.property.le _)]
    exact dipole_norm_scale hs hQ _ r
  rw [he] at hl
  refine hl.congr fun i => ?_
  have hr : 0 ≤ ((2:ℝ)^j)^(2*Δ) := Real.rpow_nonneg (by positivity) _
  rw [responseWindow,vector,map_smul,norm_smul_of_nonneg hr]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
