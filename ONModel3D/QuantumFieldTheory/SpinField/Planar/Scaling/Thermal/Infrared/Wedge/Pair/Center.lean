module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Line

/-! The angular projection and the translation law only need the
spectral floor and an eigenvector in the open unit interval above it. -/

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

theorem translated (h₀ : v ≠ 0) (hr : radius v < 1/3) (hs : ‖w‖ < 1/3)
    (hg : Good (shift ![v,-v] w)) :
    ⟪x,pairAt K Δ (v+w) (-v+w)⟫_ℝ =
      (2 * radius v)^d * ⟪x,Dipole.base K Δ⟫_ℝ := by
  have ht := hf.translate h hd h₀ hr hs hg hx.band
  have hz : shift ![v,-v] w = ![v+w,-v+w] := by funext j; fin_cases j <;> rfl
  rw [hz,plain,plain] at ht
  have ha := radius_pos h₀
  have hu : radius ((radius v)⁻¹ • v) = 1 := by
    rw [radius_smul (inv_pos.mpr ha).le,inv_mul_cancel₀ ha.ne']
  have hi (y : Magnetic K Δ) :
      ⟪x,y⟫_ℝ = ⟪x,Energy.cut h.conformal h.bounded d y⟫_ℝ := by
    have hm := Energy.cut_perp h.conformal h.bounded d y x hx.band
    rwa [inner_sub_right,sub_eq_zero] at hm
  have he := Channel.projection_angle h (t := 1/2) (by norm_num) (by norm_num) hv hW hd₀ hd' hu
  have hh := Dipole.eigen_shot h hx hu ha (hr.trans (by norm_num))
  rw [hi (shot K Δ (1/2) _),he,← hi _,Dipole.shot_axis (by norm_num) (by norm_num),
    shot,smul_inv_smul₀ ha.ne'] at hh
  rw [Dipole.base,← hh]
  simp only [pairAt,traceAt,Fin.sum_univ_two,add_sub_add_right_eq_sub,
    inner_sub_right,real_inner_smul_right,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Pair
end
