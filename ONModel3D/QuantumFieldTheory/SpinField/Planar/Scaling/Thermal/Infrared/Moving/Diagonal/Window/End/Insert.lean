module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Seed
import Mathlib.Tactic.FieldSimp

/-! Read the projected dipole by shrinking a neutral antipodal label.
The angular column test controls the case of zero overlap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window.End

open Critical Filter QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Dose.Leg (Geometry)
open Dose.Leg.Insert (neutral)
open Dose.Neutral.Dipole (vacuum shot pairAt traceAt unitAxis antipodal axis_unit)
open Dose.Neutral.Fourier (Label)
open Correlation (tick tick_unit)
open Uniqueness.Rank.Radial Angular
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d e : ℝ} {y : Dose.Leg.Magnetic K Δ}

private theorem ground_nonneg (g : Geometry K Δ) (he : 0 < e) (hf : Channel.Floor K Δ e)
    (hc : ⟪y,vacuum K Δ⟫_ℝ = 0) (hp : Wedge.Positive y) :
    0 ≤ ⟪y,Channel.ground g e⟫_ℝ := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have h₁ : (1/2:ℝ) < 1 := by norm_num
  have hl := (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ)
    (Replica.Endpoint.limit g hf he hh h₁)
  refine ge_of_tendsto hl (Eventually.of_forall fun j => ?_)
  let t := tick j * (1/2:ℝ)
  have ht : 0 < t := mul_pos (tick_unit j).1 hh
  have ht' : t < 1 := (mul_le_of_le_one_left hh.le (tick_unit j).2).trans_lt h₁
  let z := t • unitAxis
  let a : Label 0 := ⟨![z,-z],antipodal axis_unit ht ht',![true,false],by decide⟩
  have ha : traceAt K Δ z (-z) = (radius (z- -z)^(2*Δ)/2) • a.read K Δ := by
    rw [Label.read, Dose.Neutral.Fourier.two a.neutral]
    rfl
  change 0 ≤ ⟪y,(t^e)⁻¹ • (traceAt K Δ z (-z) - vacuum K Δ)⟫_ℝ
  rw [ha, real_inner_smul_right, inner_sub_right, hc, sub_zero, real_inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg ht.le _))
    (mul_nonneg (div_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) zero_le_two) (hp.word 0 a))

private theorem tangent_pos {u v : ℝ} (hu : 0 < u) : Wedge.Tangent u v := by
  intro ε hε
  refine ⟨v,v^2/u,by simpa only [sub_self, abs_zero] using hε,fun t => ?_⟩
  apply nonneg_of_mul_nonneg_right _ hu
  have hh : u*(u + 2*v*t + (v^2/u)*t^2) = (u+v*t)^2 := by field_simp; ring
  rw [hh]
  exact sq_nonneg _

theorem inserts {Q : FieldLaw 2} {μ : Crossing.Spectrum}
    (r : Bond.Radial Q Δ μ) (hR : r.K = K)
    (horth : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω))) (hw : WordBound Q)
    (p : Angular.Profile K Δ) (hu : Δ ≤ 3/4) (he : 0 < e) (hf : Channel.Floor K Δ e)
    (hn : y ∈ neutral K Δ) (hc : ⟪y,vacuum K Δ⟫_ℝ = 0) (hp : Wedge.Positive y)
    (hcol : ∀ s, 0 < s → s < 1/4 → p.Positive hu s y (Channel.ground p.geometry e)) :
    Wedge.Inserts d e y (Channel.ground p.geometry e) := by
  subst K
  rcases (ground_nonneg p.geometry he hf hc hp).eq_or_lt with hz | hz
  · exact Column.inserts r horth p hw hu hn (Wedge.Ground.neutral p.geometry e) hc
      (Channel.ground_eigen p.geometry he hf) hz.symm (flip_ground p.geometry 0 e) hcol d
  · exact ⟨0,Eventually.of_forall fun _ _ => tangent_pos hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window.End
