module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Point

/-! Two nonnegative tests separated by a fixed annulus. The positive
box normalization rules out a zero Newton coefficient, so the
transverse covariance of this pair is strictly positive. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Decay.Flat QFTInfra.Foundation
open OrderedPhase (newtonPair integrable_newton_pair)
open scoped Topology

/-- The inner test fits in the unit box. The outer test stays strictly
outside the box of radius four. -/
structure Separated (f g : RealTest) : Prop where
  left : ∀ x, 0 ≤ f x
  right : ∀ x, 0 ≤ g x
  near : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1
  far : ∀ x, g x ≠ 0 → 4 < ‖x‖ ∧ ‖x‖ ≤ 12

private theorem positive_pair {f g : RealTest} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {x y : Point 2} (hxy : x ≠ y) (hx : f x ≠ 0) (hy : g y ≠ 0) :
    0 < newtonPair f g := by
  let F (p : Point 2 × Point 2) := f p.1 * g p.2 * newtonValue (p.1 - p.2)
  have he : newtonPair f g = ∫ p, F p := by
    simp only [newtonPair,F,newtonValue,Pi.sub_apply,div_eq_mul_inv]
  have hi : Integrable F := by
    simpa only [F,newtonValue,Pi.sub_apply,div_eq_mul_inv] using integrable_newton_pair f g
  have hn : 0 ≤ F := fun p =>
    mul_nonneg (mul_nonneg (hf _) (hg _)) (by unfold newtonValue; positivity)
  have hd := sub_ne_zero.mpr hxy
  have hc : ContinuousAt F (x,y) :=
    ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).continuousAt.mul
      ((continuousAt_newtonValue hd).tendsto.comp
        (show Tendsto (fun p : Point 2 × Point 2 => p.1 - p.2) (𝓝 (x,y)) (𝓝 (x - y)) from
          (continuous_fst.sub continuous_snd).continuousAt))
  have hp : F (x,y) ≠ 0 := by
    have h := Real.sqrt_pos.mpr (sum_sq_pos hd)
    exact mul_ne_zero (mul_ne_zero hx hy) (by
      change (4 * Real.pi * Real.sqrt (∑ i, (x - y) i ^ 2))⁻¹ ≠ 0
      positivity)
  rw [he, integral_pos_iff_support_of_nonneg hn hi]
  exact volume.measure_pos_of_mem_nhds (x := (x,y)) (hc.eventually_ne hp)

private theorem spot_ne (x : Point 2) {r : ℝ} (hr : 0 < r) : spot x hr x ≠ 0 := by
  rw [spot, OrderedPhase.Flat.scaledWindow_apply, sub_self, smul_zero, plateau_one (by simp)]
  exact one_ne_zero

theorem windows {D : ℝ} {P : FieldLaw 2} (h : InWindow D P) (hn : Newton P) :
    ∃ f g : RealTest, Separated f g ∧
      0 < ∫ ω, ω (componentTest 1 f) * ω (componentTest 1 g) ∂P.toMeasure := by
  obtain ⟨c,hc,hp⟩ := hn
  have hpos : 0 < c := by
    obtain ⟨_,_,_,_,hl⟩ := h
    have hv := ge_of_tendsto' (tendsto_reading hl plateau) fun i => reading_half _ _
    have he := hp plateau plateau plateauBump.hasCompactSupport plateauBump.hasCompactSupport
    simp only [sq,he] at hv
    exact lt_of_le_of_ne hc (fun h0 => by rw [← h0, zero_mul] at hv; norm_num at hv)
  let ξ : Point 2 := Pi.single 0 8
  have hξ : ‖ξ‖ = 8 := by norm_num [ξ,Pi.norm_single]
  have hne : 0 ≠ ξ := by
    intro he
    rw [← he,norm_zero] at hξ
    norm_num at hξ
  have ha : 0 < (1 / 4 : ℝ) := by norm_num
  let f := spot 0 ha
  let g := spot ξ zero_lt_one
  refine ⟨f,g,⟨spot_nonneg _ _, spot_nonneg _ _, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hlt := norm_of_spot hx
    rw [sub_zero] at hlt
    linarith
  · intro x hx
    have hlt := norm_of_spot hx
    have hv := norm_le_norm_sub_add ξ x
    rw [norm_sub_rev] at hv
    constructor <;> linarith [norm_le_norm_sub_add x ξ]
  · have he := h.pair_direction (EuclideanSpace.single 1 1) f g
    rw [PiLp.norm_single,norm_one,one_pow,one_mul,
      hp f g (spot_compact _ _) (spot_compact _ _)] at he
    exact he.symm ▸ mul_pos hpos (positive_pair (spot_nonneg _ _) (spot_nonneg _ _)
      hne (spot_ne _ ha) (spot_ne _ zero_lt_one))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton
