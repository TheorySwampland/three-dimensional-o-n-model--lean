module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Strength

/-! A unit vector on the first neutral line has its sign fixed by one
ordinary two-leg test. The same sign is transported from the terminal
component of a backward orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared hiding sample
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open Thermal.Bond.Single
open Stress.Multiple.Expansion.Window
open Thermal.Infrared.Correlation (Plane density density_eq Active)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

namespace Unit

open Thermal.Dose.Neutral.Dipole (pairAt traceAt shot shot_axis unitAxis axis_unit
  antipodal plain)
open Thermal.Dose.Leg.Insert (neutral)

theorem base_nonneg (hp : PairPositive x) (hz : ⟪x,vacuum K Δ⟫_ℝ = 0) :
    0 ≤ ⟪x,base K Δ⟫_ℝ := by
  let v := (1/2:ℝ) • unitAxis
  have hg : Good (![v,-v] : Config 2 2) :=
    antipodal axis_unit (by norm_num) (by norm_num)
  have hh := hp _ hg
  rw [base,← shot_axis,shot,pairAt,inner_sub_right,hz,sub_zero,
    traceAt,real_inner_smul_right,Fin.sum_univ_two]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) zero_le_two) hh

theorem sign (g : Geometry K Δ) (hf : Channel.Floor K Δ e) (he : 0 < e)
    (hi : Inverse (magneticExtension K) Δ J p x t u)
    (hs : Summit (magneticExtension K) Δ x t u e y)
    (hp : PairPositive y) (hz : ⟪y,vacuum K Δ⟫_ℝ = 0)
    (hn : ‖x‖ = 1) (hl : x ∈ ℝ ∙ ground g e) :
    ⟪x,ground g e⟫_ℝ = ‖ground g e‖ := by
  have hy := Channel.ground_eigen g he hf
  have hh := base_nonneg hp hz
  rw [ground_read (h := g) hs.eigen.band hf he,← hi.pair g.conformal g.bounded hs hy] at hh
  have ha : 0 ≤ ⟪x,ground g e⟫_ℝ :=
    nonneg_of_mul_nonneg_right hh (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨a,ha'⟩ := Submodule.mem_span_singleton.mp hl
  rw [← ha',norm_smul,Real.norm_eq_abs] at hn
  rw [← abs_of_nonneg ha,← ha',real_inner_smul_left,real_inner_self_eq_norm_sq,abs_mul,
    abs_of_nonneg (sq_nonneg ‖ground g e‖),sq,← mul_assoc,hn,one_mul]

theorem line (g : Geometry K Δ) (hf : Channel.Floor K Δ e) (he : 0 < e)
    (hi : Inverse (magneticExtension K) Δ J p x t u)
    (hs : Summit (magneticExtension K) Δ x t u e y)
    (hp : PairPositive y) (hz : ⟪y,vacuum K Δ⟫_ℝ = 0)
    (hn : ‖x‖ = 1) (hl : x ∈ ℝ ∙ ground g e) :
    Eigen (magneticExtension K) Δ e x ∧
      ⟪x,base K Δ⟫_ℝ = (1/2:ℝ)^e * ‖ground g e‖ := by
  refine ⟨?_,(ground_read (h := g) hs.band hf he).trans
    (congrArg ((1/2:ℝ)^e * ·) (sign g hf he hi hs hp hz hn hl))⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hl
  intro s hs'
  rw [← ha,map_smul,Channel.ground_eigen g he hf _ hs',smul_comm]

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
