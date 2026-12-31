module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Power

/-! Amplify the exterior damping only on a fixed low band. The two exponents are chosen before the law, and the iteration depth after the uniform constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Heat

open Filter Network.Flow
open Stress.Insertion.Radial (flow)
open scoped Topology

def Gap (s : Data Q K Δ) (t : Spacing) (ε C : ℝ) : Prop :=
  ∀ {r R : Spacing}, r.val = R.val * t.val → ∀ X ∈ Inner Q 0 r, ∀ Y ∈ Outer s 0 R,
    |⟪X,Y⟫| ≤ ε * ‖Y‖ * ‖X‖ + C * (∫ ω, |Y ω| ∂Q.toMeasure) * ‖X‖

theorem gap_of_damping (s : Data Q K Δ) {p B C ε : ℝ} {t : Spacing} {n : ℕ}
    (hp : 0 ≤ p) (ht : t.val < 1) (hB : 1 < B) (hC : 0 ≤ C)
    (htp : t.val^p ≤ ε/2) (hn : C * ((B⁻¹)^n)^2 ≤ ε/2)
    (hd : Damping s B C (p+2)) : Gap s t ε (((B⁻¹)^n)^(-p) * C) := by
  intro r R hr X hX Y hY
  let x := inward s 0 r ⟨X,hX⟩
  let y := outward s 0 R ⟨Y,hY⟩
  let u := (B⁻¹)^n
  let a := ∫ ω, |Y ω| ∂Q.toMeasure
  have hu := Multiple.Expansion.unit_pow (unit_inv hB) n
  have h := hd R ⟨Y,hY⟩ n
  rw [step_pow s hB] at h
  have he : u^(-p) * ((B⁻¹)^(p+2))^n = u^2 := by
    rw [← Real.rpow_mul_natCast (unit_inv hB).1.le,mul_comm (p+2),
      Real.rpow_natCast_mul (unit_inv hB).1.le]
    change u^(-p) * u^(p+2) = u^2
    rw [← Real.rpow_add hu.1,neg_add_cancel_left,Real.rpow_two]
  have hy : ‖y‖ ≤ ‖Y‖ := outward_norm s 0 R ⟨Y,hY⟩
  have hx : ‖x‖ ≤ ‖X‖ := inward_norm s 0 r ⟨X,hX⟩
  have hw : 0 ≤ u^(-p) := Real.rpow_nonneg hu.1.le _
  have hk : t.val^p * ‖y‖ + u^(-p) * ‖flow (magneticExtension K) Δ u y‖ ≤
      ε * ‖Y‖ + u^(-p) * C * a := by
    refine (add_le_add (mul_le_mul htp hy (norm_nonneg _) ((Real.rpow_nonneg
      t.property.le _).trans htp)) (mul_le_mul_of_nonneg_left h hw)).trans ?_
    change ε/2 * ‖Y‖ + u^(-p) * (C * (a + ((B⁻¹)^(p+2))^n * ‖Y‖)) ≤ _
    have hn' : C * (u^(-p) * ((B⁻¹)^(p+2))^n) ≤ ε/2 := by rw [he]; exact hn
    linarith only [mul_le_mul_of_nonneg_right hn' (norm_nonneg Y)]
  rw [crossed s 0 hr ht.le ⟨X,hX⟩ ⟨Y,hY⟩,← add_mul]
  have hε : 0 ≤ ε := by linarith only [htp, Real.rpow_nonneg t.property.le p]
  exact (truncate s hp ⟨t.property,ht.le⟩ hu x y).trans (mul_le_mul hk hx
    (norm_nonneg _) (add_nonneg (mul_nonneg hε (norm_nonneg _))
      (mul_nonneg (mul_nonneg hw hC) (integral_nonneg fun _ => abs_nonneg _))))

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
    {k : I → Kernel 2} {δ : I → ℝ} {P : I → FieldLaw 2} {G : I → Reference.Source}

theorem gap (s : Spectrum Q Δ)
    (hf : ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hm : Fourth l P) (ha : Arbitrary l k δ Q Δ)
    {t : Spacing} (ht : t.val < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ᶠ i in l, ∀ v : Data (P i) (k i) (δ i), Gap v t ε C := by
  obtain ⟨p,hp⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one t.property.le ht).eventually
    (gt_mem_nhds (half_pos he))).exists
  obtain ⟨B,hB,C,hC,hd⟩ := damping s hf hb hm ha (le_add_of_nonneg_left (Nat.cast_nonneg p) : (2:ℝ) ≤ (p:ℝ)+2)
  have hx := unit_inv hB
  have hn := ((tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le
    (inv_lt_one_of_one_lt₀ hB)).pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hn
  obtain ⟨n,h⟩ := (hn.eventually (gt_mem_nhds (half_pos he))).exists
  refine ⟨_,mul_nonneg (Real.rpow_nonneg (pow_nonneg hx.1.le n) (-(p:ℝ)))
    (zero_le_one.trans hC),?_⟩
  filter_upwards [hd] with i hi v
  exact gap_of_damping v (Nat.cast_nonneg p) ht hB (zero_le_one.trans hC)
    (by rw [Real.rpow_natCast]; exact hp.le) h.le (hi v)

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
