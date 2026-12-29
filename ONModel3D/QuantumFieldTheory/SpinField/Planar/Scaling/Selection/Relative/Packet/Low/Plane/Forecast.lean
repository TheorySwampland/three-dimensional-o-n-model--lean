module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Forecast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the quadratic correction to a low insertion at the zero
plane. Heights stay at most one, so its moments are bounded by the
cubic price used in the original finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Stress MeasureTheory
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane
open QFTInfra.Foundation (Point radius)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Plane.Projection (upper lower)
open NonGaussian (betaChi)
open scoped ENNReal RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x e : Point 2} {ι : Type*} [Fintype ι]

local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "above" => info (upper normal 0)
local notation "below" => info (lower normal 0)

private theorem upper_insertion (z : space Q Δ) (hx : x 0 = 0) (he : e 0 = 1) (t : Spacing) :
    AEStronglyMeasurable[above] (emission s h d z (t.val • e+x) (halfHeight t)) μ := by
  refine ((chamber_mem s _ _ _).mp (emission_inside s h z _ _)).mono (info_mono fun y hy => ?_)
  have ht := (norm_le_pi_norm (y - (t.val • e+x)) 0).trans (Collision.norm_le_radius _)
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,hx,mul_one,add_zero] at ht
  rw [Geometry.interaction_radius] at ht
  have hu : radius (y - (t.val • e+x)) < t.val/2 := hy
  change 0 < y 0
  linarith only [ht,hu,neg_le_abs (y 0 - t.val),show 0 < t.val from t.property]

private theorem row_readable {Ω : Type*} {U : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ρ : Measure Ω} (M : ι → ι → ℝ) {a b : Ω → ι → ℝ}
    (ha : ∀ i, AEStronglyMeasurable[U] (fun ω => a ω i) ρ)
    (hb : ∀ i, AEStronglyMeasurable[U] (fun ω => b ω i) ρ) :
    AEStronglyMeasurable[U] (fun ω => rowPair M (a ω) (b ω)) ρ := by
  have hsum (A : ι → Ω → ℝ) (hA : ∀ i, AEStronglyMeasurable[U] (A i) ρ)
      (S : Finset ι) : AEStronglyMeasurable[U] (fun ω => ∑ i ∈ S, A i ω) ρ := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (aestronglyMeasurable_const (b := (0:ℝ)))
    | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hA j).add ih
  have hterm (i j : ι) : AEStronglyMeasurable[U] (fun ω => a ω i * M i j * b ω j) ρ :=
    ((ha i).mul (aestronglyMeasurable_const (b := M i j))).mul (hb j)
  exact hsum _ (fun i => hsum _ (hterm i) Finset.univ) Finset.univ

private theorem correction_observation (M : ι → ι → ℝ) (hM : ∀ i j, |M i j| ≤ 1)
    {a b : Field 2 → ι → ℝ} {r : Spacing}
    (ha : ∀ᵐ ω ∂μ, ProbabilityRow (a ω)) (hb : ∀ᵐ ω ∂μ, ProbabilityRow (b ω))
    (hA : ∀ i, AEStronglyMeasurable[info (remote x (quarterAperture r))] (fun ω => a ω i) μ)
    (hB : ∀ i, AEStronglyMeasurable[info (remote x (quarterAperture r))] (fun ω => b ω i) μ) :
    ∃ B : Radial.Ambient Q, B ∈ Radial.exterior s x (quarterAperture r) ∧ ‖B‖ ≤ 3 ∧
      ⇑B =ᵐ[μ] (fun ω => correctedPair M (a ω) (b ω)) := by
  let F (ω : Field 2) := correctedPair M (a ω) (b ω)
  have hm : AEStronglyMeasurable[info (remote x (quarterAperture r))] F μ :=
    (aestronglyMeasurable_const.mul (row_readable M hA hB)).sub (row_readable M hB hB)
  have hbd : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ 3 := by
    filter_upwards [ha,hb] with ω h₁ h₂
    exact (Real.norm_eq_abs _).trans_le (corrected_abs M hM h₁ h₂)
  let hF := MemLp.of_bound (p := 2) (hm.mono (info_le _)) 3 hbd
  let B := hF.toLp F
  have heq : ⇑B =ᵐ[μ] F := hF.coeFn_toLp
  refine ⟨B,(remote_mem s x _ _).mpr (hm.congr heq.symm),?_,heq⟩
  have hn := Lp.norm_le_of_ae_bound (show 0 ≤ (3:ℝ) by norm_num)
    (show ∀ᵐ ω ∂μ, ‖B ω‖ ≤ 3 from by filter_upwards [heq,hbd] with ω hh hw; rwa [hh])
  have hprob : measureUnivNNReal μ = 1 := by
    apply ENNReal.coe_injective
    rw [coe_measureUnivNNReal,ENNReal.coe_one,measure_univ]
  simpa [hprob] using hn

theorem near_prediction {ν : Collision.State} {S : LatticeFamily} {probe : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : probe ≠ 0) (hQ : Q ∈ clusterLaws ν S probe)
    (hd₀ : 0 ≤ d) (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z) (hx : x 0 = 0)
    (he : e 0 = 1) (he' : radius e = 1)
    {b : Spacing} (hb : b.val ≤ 1) {κ δ C q : ℝ} {p : ℕ} (hp' : 2 ≤ p)
    (hpq : (p:ℝ).HolderConjugate q) (hκ : 0 < κ) (hκ' : κ < 1/2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hδκ : 8*δ ≤ (16:ℝ)^(-(2+κ)/κ))
    (M : ι → ι → ℝ) (hMs : ∀ i j, M i j = M j i) (hM : ∀ i j, |M i j| ≤ 1)
    (A : Field 2 → ι → ℝ) (hA : ∀ᵐ ω ∂μ, ProbabilityRow (A ω))
    (hAn : ∀ i, AEStronglyMeasurable[below] (fun ω => A ω i) μ)
    (hAe : ∀ (r : Spacing), r.val ≤ b.val → ∀ i,
      AEStronglyMeasurable[info (remote x (quarterAperture r))] (fun ω => A ω i) μ)
    (hhole : ∀ (r : Spacing), r.val ≤ b.val → ∃ f : Field 2 → ι → ℝ,
      (∀ᵐ ω ∂μ, ProbabilityRow (f ω)) ∧
      (∀ i, AEStronglyMeasurable[above] (fun ω => f ω i) μ) ∧
      (∀ i, AEStronglyMeasurable[info (remote x (quarterAperture r))] (fun ω => f ω i) μ) ∧
      lpNorm (fun ω => rowDistance (predictedRow μ zeroRecord A ω) (f ω))
        (ENNReal.ofReal (2*q)) μ ≤ C*r.val^(1+κ)) :
    let K := nearPlaneConstant b κ δ (8*lpNorm (realize s h z) p μ*C^2) ‖z‖
    0 ≤ K ∧ ∀ t : Spacing, t.val ≤ δ*b.val/4 →
      |∫ ω, emission s h d z (t.val • e+x) (halfHeight t) ω *
        rowPair M (predictedRow μ zeroRecord A ω) (predictedRow μ zeroRecord A ω) ∂μ| ≤
          K*t.val^(-1+κ) := by
  classical
  have hh := zero_markov s hν hS hp hQ
  have hmark : Markov μ below above zeroRecord :=
    ⟨hh.le,fun X Y hX hY pX pY => by
      simpa only [mul_comm] using hh.factor Y X hY hX pY pX,
      fun X hX => (hh.shared X hX).trans and_comm⟩
  let Z (u : Spacing) := emission s h d z (u.val • e + x) (halfHeight u)
  let a := predictedRow μ zeroRecord A
  let W (ω : Field 2) := rowPair M (a ω) (a ω)
  let D (u : Spacing) := ∫ ω, Z u ω * W ω ∂μ
  let L := lpNorm (realize s h z) p μ
  let C' := 8*L*C^2
  have hCa : 0 ≤ C' := mul_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg) (sq_nonneg _)
  have ha := predicted_simplex hmark.le hA (fun i => (hAn i).mono (info_le _))
  have hWa (i : ι) : AEStronglyMeasurable (fun ω => a ω i) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono hmark.le
  have hW : MemLp W ∞ μ := by
    refine MemLp.of_bound (row_readable M hWa hWa) 1 ?_
    filter_upwards [ha] with ω hw
    change ProbabilityRow (a ω) at hw
    have hsum : ∑ i, |a ω i| = 1 :=
      (Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw.1 i)).trans hw.2
    simpa only [W,Real.norm_eq_abs,hsum,one_mul] using rowPair_abs M hM (a ω) (a ω)
  have hfamily (r : Spacing) (hr : r.val ≤ b.val) :
      ∃ B : Radial.Ambient Q, B ∈ Radial.exterior s x (quarterAperture r) ∧ ‖B‖ ≤ 3 ∧
        ∀ u : Spacing, u.val ≤ 1 → |D u-⟪Z u,B⟫| ≤ C'*(u.val^3)⁻¹*r.val^(2+2*κ) := by
    obtain ⟨f,hf,hfu,hfe,herror⟩ := hhole r hr
    obtain ⟨B,hB,hBN,hBf⟩ := correction_observation s M hM hA hf (hAe r hr) hfe
    refine ⟨B,hB,hBN,fun u hu₁ => ?_⟩
    have hpZ := emission_moment s h hd (mem_eigen.mp hz.1) hp' (u.val • e+x) (halfHeight u)
    have hread := upper_insertion (d := d) s h z hx he u
    have hcost := compensation_bound hmark (info_le _) (info_le _) M hMs hM hA hf hAn hfu
      hread (Lp.memLp (Z u)) hpq (by rw [ENNReal.ofReal_natCast]; exact hpZ)
    have hnorm : lpNorm (Z u) (ENNReal.ofReal (p:ℝ)) μ ≤ 8*(u.val^3)⁻¹*L := by
      rw [ENNReal.ofReal_natCast,emission_cost]
      refine mul_le_mul_of_nonneg_right ((low_price (R := halfHeight u) hd (by
        change u.val/2 ≤ 1
        linarith only [hu₁,show 0 < u.val from u.property])).trans_eq ?_) lpNorm_nonneg
      change ((u.val/2)^3)⁻¹ = _
      rw [div_pow,inv_div,div_eq_mul_inv]
      norm_num
    have hi (F : Radial.Ambient Q) :
        (∫ ω, Z u ω * F ω ∂μ) = ⟪Z u,F⟫ := by simp only [L2.inner_def,Real.inner_apply]
    have hZeq : ⇑(Z u) =ᵐ[μ] ⇑(Z u) := Filter.EventuallyEq.rfl
    have hCeq : (∫ ω, Z u ω * correctedPair M (A ω) (f ω) ∂μ) = ⟪Z u,B⟫ :=
      (integral_congr_ae ((hZeq).mul hBf.symm)).trans (hi B)
    have hWi : Integrable (fun ω => Z u ω * W ω) μ := by
      have hLp : MemLp (fun ω => Z u ω*W ω) 2 μ := (Lp.memLp _).fun_mul hW
      exact hLp.integrable (by norm_num)
    have hBi : Integrable (fun ω => Z u ω * correctedPair M (A ω) (f ω)) μ :=
      ((Lp.memLp (Z u)).integrable_mul (Lp.memLp B)).congr ((hZeq).mul hBf)
    simp_rw [mul_sub] at hcost
    rw [integral_sub hWi hBi,hCeq] at hcost
    replace hcost := hcost.trans (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
    have hL : 0 ≤ L := lpNorm_nonneg
    have hu0 : 0 < u.val := u.property
    refine hcost.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lpNorm_nonneg herror 2) (by positivity)).trans_eq ?_)
    rw [mul_pow,← Real.rpow_mul_natCast r.property.le]
    have hα : (1+κ)*(↑(2:ℕ):ℝ) = 2+2*κ := by push_cast; ring
    rw [hα]
    dsimp only [C']
    ring
  let B (r : Spacing) : Radial.Ambient Q :=
    if hr : r.val ≤ b.val then (hfamily r hr).choose else 0
  have hgood (r : Spacing) (hr : r.val ≤ b.val) := (hfamily r hr).choose_spec
  refine near_low s h ho (x := x) hd₀ hd hz hl he' hb hκ hκ' hδ hδ' hδκ hCa D B
    (fun r hr => ?_) (fun r hr => ?_) (fun r hr u hu => ?_)
  · simpa only [B,dite_eq_left hr] using (hgood r hr).1
  · simpa only [B,dite_eq_left hr] using (hgood r hr).2.1
  · simpa only [B,dite_eq_left hr] using (hgood r hr).2.2 u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
