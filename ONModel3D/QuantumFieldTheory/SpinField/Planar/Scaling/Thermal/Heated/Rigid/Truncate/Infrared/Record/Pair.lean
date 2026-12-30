module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Equality

/-! Determine a translation invariant dipole amplitude in every radial degree below three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Stress.Insertion
open Dose.Neutral
open Dose.Neutral.Dipole (unitAxis shot pairAt traceAt plain)
open Dose.Neutral.Fourier (cosine charge)


variable {K : Kernel 2} {x : Magnetic K Δ} {v w : Point 2}
    {p : Config 2 2} {q : Fin 2 → Bool}

variable (g : Geometry K Δ) (hv : Infrared.Pair.UnitVacuum K Δ)
    (hW : Infrared.Spin.Sector (Infrared.Pair.centered K Δ))
    (hd₀ : 1 ≤ d) (hd : d < 3) (hx : Eigen (magneticExtension K) Δ d x)
    (hi : Intrinsic x)

include g hv hW hd₀ hd hx hi

theorem Intrinsic.angle (h₀ : v ≠ 0) (hr : radius v < 1/3) (hs : ‖w‖ < 1/3)
    (hg : Good (![v+w,-v+w] : Config 2 2)) :
    ⟪x,pairAt K Δ (v+w) (-v+w)⟫_ℝ =
      (2 * radius v)^d * ⟪x,Dipole.base K Δ⟫_ℝ := by
  have ht := hi v w h₀ hr hs hg
  rw [plain,plain] at ht
  have ha := radius_pos h₀
  have hu : radius ((radius v)⁻¹ • v) = 1 := by
    rw [radius_smul (inv_pos.mpr ha).le,inv_mul_cancel₀ ha.ne']
  have hall (y : Magnetic K Δ) :
      ⟪x,y⟫_ℝ = ⟪x,Infrared.Energy.cut g.conformal g.bounded d y⟫_ℝ := by
    have hm := Infrared.Energy.cut_perp g.conformal g.bounded d y x hx.band
    rwa [inner_sub_right,sub_eq_zero] at hm
  have he := Infrared.Channel.projection_angle g (t := 1/2)
    (by norm_num) (by norm_num) hv hW hd₀ hd hu
  have hh := Dipole.eigen_shot g hx hu ha (hr.trans (by norm_num))
  rw [hall (shot K Δ (1/2) _),he,← hall _,Dipole.shot_axis (by norm_num) (by norm_num),
    shot,smul_inv_smul₀ ha.ne'] at hh
  rw [Dipole.base,← hh]
  simp only [pairAt,traceAt,Fin.sum_univ_two,add_sub_add_right_eq_sub,
    inner_sub_right,real_inner_smul_right,ht]

theorem Intrinsic.pair (hz : ⟪x,Dipole.vacuum K Δ⟫_ℝ = 0) (hp : Good p) (hq : charge q = 0) :
    ⟪x,cosine K Δ p q⟫_ℝ =
      (2 * radius (p 0 - p 1)^(d-2*Δ)) * ⟪x,Dipole.base K Δ⟫_ℝ := by
  obtain ⟨v,w,ha,rfl⟩ := Fourier.middle hp
  obtain ⟨s,hs,hv',hw'⟩ := Fourier.shrink v w
  have he : s • (![v+w,-v+w] : Config 2 2) = ![s • v + s • w,-(s • v) + s • w] := by
    funext j
    fin_cases j <;> simp [smul_add]
  have hg := hp.shrink hs.1 hs.2
  rw [he] at hg
  have ht := flow_symm g.conformal g.bounded hs x (cosine K Δ ![v+w,-v+w] q)
  have hl := hi.angle g hv hW hd₀ hd hx (smul_ne_zero hs.1.ne' ha) hv' hw' hg
  rw [pairAt,traceAt,inner_sub_right,hz,sub_zero,real_inner_smul_right,
    add_sub_add_right_eq_sub,radius_antipodal] at hl
  have hm : ⟪x,cosine K Δ ![s • v + s • w,-(s • v) + s • w] q⟫_ℝ =
      (2 * (2 * radius (s • v))^(d-2*Δ)) * ⟪x,Dipole.base K Δ⟫_ℝ := by
    have hp' := mul_pos zero_lt_two (radius_pos (smul_ne_zero hs.1.ne' ha))
    rw [Fourier.two hq,Real.rpow_sub hp']
    field_simp
    linarith only [hl]
  rw [hx _ hs,real_inner_smul_left,Fourier.flow_cosine g hs hp,real_inner_smul_right,he,hm,
    radius_smul hs.1.le,mul_left_comm (2:ℝ) s,
    Real.mul_rpow hs.1.le (mul_pos zero_lt_two (radius_pos ha)).le,
    Real.rpow_sub hs.1] at ht
  norm_num only [Nat.cast_ofNat] at ht
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_add_right_eq_sub,radius_antipodal]
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hs.1 d).ne'
  rw [ht]
  have ht' := Real.rpow_pos_of_pos hs.1 (2*Δ)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
