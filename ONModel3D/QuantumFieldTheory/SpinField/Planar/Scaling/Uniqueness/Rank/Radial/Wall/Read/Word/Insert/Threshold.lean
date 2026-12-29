module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Center

/-! Full two-leg law of a positive eigenvector up to energy three.
The angular argument is unchanged. Only the joint translation uses
positivity at both signs of a fixed comparison center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Thermal.Dose.Neutral
open Thermal.Dose.Neutral.Dipole (plain shift lower_trace)
open Thermal.Dose.Neutral.Fourier (cosine charge)
open Thermal.Dose.Neutral.Dipole (pairAt traceAt shot)
variable {v w : Point 2} {z : Config 2 2}

variable (h : Geometry K Δ) (hΩ : Thermal.Infrared.Pair.UnitVacuum K Δ)
    (hW : Spin.Sector (Thermal.Infrared.Pair.centered K Δ))
    (hf : Channel.Floor K Δ e) (he : 1 ≤ e) (hl : e ≤ d) (hd : d < 3)
    (hx : Eigen (magneticExtension K) Δ d x) (hp : PairPositive x)
include h hΩ hW hf he hl hd hx hp

theorem pair_at (hv : v ≠ 0) (hr : radius v < 1/3) (hs : ‖w‖ < 1/3)
    (hg : Good (shift ![v,-v] w)) :
    ⟪x,pairAt K Δ (v+w) (-v+w)⟫_ℝ =
      (2 * radius v)^d * ⟪x,base K Δ⟫_ℝ := by
  have ht := centered h hf he hd hx hp hv hr hs hg
  rw [show shift ![v,-v] w = ![v+w,-v+w] by funext j; fin_cases j <;> rfl,
    plain,plain] at ht
  have ha := radius_pos hv
  have hu : radius ((radius v)⁻¹ • v) = 1 := by
    rw [radius_smul (inv_pos.mpr ha).le,inv_mul_cancel₀ ha.ne']
  have hi (y : Magnetic K Δ) :
      ⟪x,y⟫_ℝ = ⟪x,Energy.cut h.conformal h.bounded d y⟫_ℝ := by
    have hm := Energy.cut_perp h.conformal h.bounded d y x hx.band
    rwa [inner_sub_right,sub_eq_zero] at hm
  have hi' := Channel.projection_angle h (t := 1/2) (by norm_num) (by norm_num)
    hΩ hW (he.trans hl) hd hu
  have hh := Dipole.eigen_shot h hx hu ha (hr.trans (by norm_num))
  rw [hi (shot K Δ (1/2) _),hi',← hi _,Dipole.shot_axis (by norm_num) (by norm_num),
    shot,smul_inv_smul₀ ha.ne'] at hh
  rw [base,← hh]
  simp only [pairAt,traceAt,Fin.sum_univ_two,add_sub_add_right_eq_sub,
    inner_sub_right,real_inner_smul_right,ht]

theorem pair_formula (hz : ⟪x,vacuum K Δ⟫_ℝ = 0) (hg : Good z) :
    ⟪x,plain K Δ z⟫_ℝ = 2 * radius (z 0 - z 1)^(d-2*Δ) * ⟪x,base K Δ⟫_ℝ := by
  obtain ⟨v,w,ha,rfl⟩ := Fourier.middle hg
  obtain ⟨s,hs,hv',hw'⟩ := Fourier.shrink v w
  have he' : s • (![v+w,-v+w] : Config 2 2) = ![s • v + s • w,-(s • v) + s • w] := by
    funext j
    fin_cases j <;> simp [smul_add]
  have hg' := hg.shrink hs.1 hs.2
  rw [he'] at hg'
  have ht := flow_symm h.conformal h.bounded hs x (plain K Δ ![v+w,-v+w])
  have hh := pair_at (h := h) hΩ hW hf he hl hd hx hp (smul_ne_zero hs.1.ne' ha) hv' hw' (by
    rwa [show shift ![s • v,-(s • v)] (s • w) = ![s • v + s • w,-(s • v) + s • w] by
      funext j; fin_cases j <;> rfl])
  rw [pairAt,traceAt,inner_sub_right,hz,sub_zero,real_inner_smul_right,Fin.sum_univ_two,
    add_sub_add_right_eq_sub,radius_antipodal] at hh
  have hm : ⟪x,plain K Δ ![s • v + s • w,-(s • v) + s • w]⟫_ℝ =
      2 * (2 * radius (s • v))^(d-2*Δ) * ⟪x,base K Δ⟫_ℝ := by
    have hp' := mul_pos zero_lt_two (radius_pos (smul_ne_zero hs.1.ne' ha))
    rw [plain,Real.rpow_sub hp']
    field_simp
    linarith only [hh]
  have hp' : flow (magneticExtension K) Δ s (plain K Δ ![v+w,-v+w]) =
      s^(2*Δ) • plain K Δ (s • (![v+w,-v+w] : Config 2 2)) := by
    rw [plain,plain,map_add,flow_state h.conformal h.bounded hs _ hg,
      flow_state h.conformal h.bounded hs _ hg,← smul_add,energy_eq _ _ hs.1]
    norm_num
  rw [hx _ hs,real_inner_smul_left,hp',real_inner_smul_right,he',hm,
    radius_smul hs.1.le,mul_left_comm (2:ℝ) s,
    Real.mul_rpow hs.1.le (mul_pos zero_lt_two (radius_pos ha)).le,
    Real.rpow_sub hs.1] at ht
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_add_right_eq_sub,radius_antipodal]
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hs.1 d).ne'
  rw [ht]
  have hpos := Real.rpow_pos_of_pos hs.1 (2*Δ)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
