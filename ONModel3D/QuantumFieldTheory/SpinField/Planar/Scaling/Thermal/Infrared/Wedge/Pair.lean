module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Pair.Center

/-! The neutral two-leg amplitude has a common scale factor at every
energy in the specified band, for arbitrary interior configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Pair

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion Stress.Insertion.Radial
open Stress.Geometry
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral
open Dose.Neutral.Dipole (unitAxis shot shift pairAt traceAt plain)
open Dose.Neutral.Fourier (cosine charge)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d e : ℝ} {x : Magnetic K Δ}
    {v w : Point 2} {p : Config 2 2} {q : Fin 2 → Bool}

variable (h : Geometry K Δ) (hv : Infrared.Pair.UnitVacuum K Δ)
    (hW : Spin.Sector (Infrared.Pair.centered K Δ)) (hf : Channel.Floor K Δ e)
    (hd₀ : 1 ≤ d) (hd : d < e+1) (hd' : d < 3)
    (hx : Eigen (magneticExtension K) Δ d x)

include h hv hW hf hd₀ hd hd' hx

theorem response (hz : ⟪x,Dipole.vacuum K Δ⟫_ℝ = 0) (hp : Good p) (hq : charge q = 0) :
    ⟪x,cosine K Δ p q⟫_ℝ =
      (2 * radius (p 0 - p 1)^(d-2*Δ)) * ⟪x,Dipole.base K Δ⟫_ℝ := by
  obtain ⟨v,w,ha,rfl⟩ := Fourier.middle hp
  obtain ⟨s,hs,hv',hw'⟩ := Fourier.shrink v w
  have he : s • (![v+w,-v+w] : Config 2 2) = ![s • v + s • w,-(s • v) + s • w] := by
    funext j
    fin_cases j <;> simp [smul_add]
  have hg := hp.shrink hs.1 hs.2
  rw [he] at hg
  have ht := flow_symm h.conformal h.bounded hs x (cosine K Δ ![v+w,-v+w] q)
  have hl := translated h hv hW hf hd₀ hd hd' hx (smul_ne_zero hs.1.ne' ha) hv' hw' (by
    rwa [show shift ![s • v,-(s • v)] (s • w) = ![s • v + s • w,-(s • v) + s • w] by
      funext j; fin_cases j <;> rfl])
  rw [pairAt,traceAt,inner_sub_right,hz,sub_zero,real_inner_smul_right,
    add_sub_add_right_eq_sub,radius_antipodal] at hl
  have hm : ⟪x,cosine K Δ ![s • v + s • w,-(s • v) + s • w] q⟫_ℝ =
      (2 * (2 * radius (s • v))^(d-2*Δ)) * ⟪x,Dipole.base K Δ⟫_ℝ := by
    have hp' := mul_pos zero_lt_two (radius_pos (smul_ne_zero hs.1.ne' ha))
    rw [Fourier.two hq,Real.rpow_sub hp']
    field_simp
    linarith only [hl]
  rw [hx _ hs,real_inner_smul_left,Fourier.flow_cosine h hs hp,real_inner_smul_right,he,hm,
    radius_smul hs.1.le,mul_left_comm (2:ℝ) s,
    Real.mul_rpow hs.1.le (mul_pos zero_lt_two (radius_pos ha)).le,
    Real.rpow_sub hs.1] at ht
  norm_num only [Nat.cast_ofNat] at ht
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_add_right_eq_sub,radius_antipodal]
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hs.1 d).ne'
  rw [ht]
  have ht' := Real.rpow_pos_of_pos hs.1 (2*Δ)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Pair
end
