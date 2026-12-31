module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Address
import Mathlib.Tactic.Positivity

/-! At any depth all leaves have the original marginal. Coloring only
requires control of products for separated translates of the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

open Reference MeasureTheory Stress QFTInfra.Foundation
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Packet Letter.Packet.Field Letter.Packet.Field.Mixture
open Meet.Restart.Tagged.Omit (Influence)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m p r : ℕ}
    {Δ a κ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {W : Reader A} {V : Field 2 → A → ℝ}

theorem transport {f : Field 2 → Field 2} (hf : MeasurePreserving f μ.toMeasure μ.toMeasure)
    {g : Field 2 → ℝ} (hg : Measurable g) :
    (∫ ω, g (f ω) ∂μ.toMeasure) = ∫ ω, g ω ∂μ.toMeasure := by
  conv_rhs => rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm

def root (p : ℕ) (V : Field 2 → A → ℝ) (ω : Field 2) := Real.sqrt (Variation V ω ^ p)

theorem measurable_root (hv : Tangent μ a φ V) (p : ℕ) : Measurable (root p V) := by
  have hm : Measurable (Variation V) := Finset.measurable_sum _ fun b _ => (hv.measurable b).abs
  exact (hm.pow_const p).sqrt

theorem joint (hc : Meet.Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hp : 0 < p) (hr : 0 < r) (hk : Influence K κ) (hκ : 0 ≤ κ)
    (h : Contraction μ a φ (G Δ K W)) (hv : Tangent μ a φ V)
    {Y : ℝ} (hY : 0 ≤ Y) (hpair : ∀ i j : Site, (r:ℝ) ≤ ‖i - j‖ →
      (∫ ω, root p V (Meet.Restart.shift i ω) * root p V (Meet.Restart.shift j ω)
        ∂μ.toMeasure) ≤ Y) (n : ℕ) :
    B μ p (((G Δ K W)^n) V) ≤ (κ^n)^p * ((r^3:ℕ):ℝ)^p *
      ((2:ℝ)^p * ((width m:ℝ)^3)^n * B μ p V +
       (((width m:ℝ)^3)^n)^(2*p) * (((width m:ℝ)^3)^n)^2 * Y) := by
  obtain ⟨I,_,u,hu,hcard,hv'⟩ := address hc hk hκ h n
  let s := (Sensor.D Δ m)^[n]
  have hs := (Sensor.preserving hμ m).iterate n
  let f (i : I) := Meet.Restart.shift (u i) ∘ s
  have hf (i : I) : MeasurePreserving (f i) μ.toMeasure μ.toMeasure :=
    (Meet.Restart.preserving hμ _).comp hs
  let x (i : I) := Variation V ∘ f i
  have hm : Measurable (Variation V) := Finset.measurable_sum _ fun b _ => (hv.measurable b).abs
  have hdiag := Color.integral (x := x) u hu hr hp hcard (B_nonneg μ p V) hY
    (fun i => (hf i).integrable_comp_of_integrable (integrable_power hv p))
    (fun i _ => variation_nonneg V _) (fun i => (transport (hf i) (hm.pow_const p)).le)
    (fun i j hij => (transport hs (((measurable_root hv p).comp (Meet.Restart.measurable_shift
      (u i))).mul ((measurable_root hv p).comp (Meet.Restart.measurable_shift
      (u j))))).le.trans (hpair _ _ hij))
  have hi : Integrable (fun ω => (∑ i, x i ω)^p) μ.toMeasure := by
    obtain ⟨C,hC⟩ := hv.bounded
    have hm' : Measurable (fun ω => ∑ i, x i ω) :=
      Finset.measurable_sum _ fun i _ => hm.comp (hf i).measurable
    refine (integrable_const ((∑ _ : I, C)^p)).mono' (hm'.pow_const p).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    have hn (i : I) : 0 ≤ x i ω := variation_nonneg V _
    rw [norm_pow,Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => hn i))]
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hn i))
      (Finset.sum_le_sum fun _ _ => hC _) p
  refine le_trans (b := ∫ ω, (κ^n)^p * (∑ i, x i ω)^p ∂μ.toMeasure) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (variation_nonneg _ _) p)
      (hi.const_mul _) (.of_forall fun ω => ?_)
    dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (variation_nonneg _ _) (hv' V hv ω) p
  rw [integral_const_mul,mul_assoc ((κ^n)^p)]
  exact mul_le_mul_of_nonneg_left hdiag (by positivity)

theorem crude (hc : Meet.Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hp : 0 < p) (hk : Influence K κ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (h : Contraction μ a φ (G Δ K W)) (hv : Tangent μ a φ V) (n : ℕ) :
    lpNorm (Variation (((G Δ K W)^n) V)) p μ.toMeasure ≤
      ((width m:ℝ)^3)^n * lpNorm (Variation V) p μ.toMeasure := by
  obtain ⟨I,_,u,hu,hcard,hv'⟩ := address hc hk hκ h n
  let f (i : I) := Meet.Restart.shift (u i) ∘ (Sensor.D Δ m)^[n]
  have hf (i : I) : MeasurePreserving (f i) μ.toMeasure μ.toMeasure :=
    (Meet.Restart.preserving hμ _).comp ((Sensor.preserving hμ m).iterate n)
  let x (i : I) := Variation V ∘ f i
  have hx (i : I) (_ : i ∈ Finset.univ) : MemLp (x i) p μ.toMeasure :=
    (variation_mem hv _).comp_measurePreserving (hf i)
  refine (lpNorm_mono_real (memLp_finsetSum' _ hx) ?_).trans
    ((lpNorm_sum_le hx (by exact_mod_cast hp)).trans ?_)
  · intro ω
    rw [Real.norm_of_nonneg (variation_nonneg _ _),Finset.sum_apply]
    exact (hv' V hv ω).trans (mul_le_of_le_one_left
      (Finset.sum_nonneg fun i _ => variation_nonneg V _) (pow_le_one₀ hκ hκ'))
  have he (i : I) : lpNorm (x i) p μ.toMeasure = lpNorm (Variation V) p μ.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    have hm : Measurable (Variation V) := Finset.measurable_sum _ fun b _ => (hv.measurable b).abs
    rw [show x i = Variation V ∘ f i from rfl,eLpNorm_comp_measurePreserving
      hm.aestronglyMeasurable (hf i)]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard lpNorm_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
