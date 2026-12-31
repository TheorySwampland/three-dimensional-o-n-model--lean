module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Clip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Between two separated leaves move the first one to the origin.
The squared half-order root mean and the doubled moment pay respectively
for the independent and additive parts of the two-test estimate. -/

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

open Recovery.Smooth.Exterior

private theorem inner_root (ha : a ≤ 1/2) (hv : Tangent μ a φ V) (p : ℕ) :
    Measurable[information (core (1/2))] (root p V) := by
  let _ : MeasurableSpace (Field 2) := information (core a)
  have hm : Measurable[information (core a)] (Variation V) :=
    Finset.measurable_sum _ fun b _ => (hv.inside b).abs
  exact ((hm.pow_const p).sqrt).mono
    (information_mono fun _ hx => le_trans hx ha) le_rfl

private theorem outer_shift {t : ℕ} (i : Site) (hi : (t:ℝ)+1 ≤ ‖i‖) :
    @Measurable (Field 2) (Field 2)
      (information (Recovery.Smooth.Exterior.outside t)) (information (core (1/2)))
      (Meet.Restart.shift i) := by
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information (Recovery.Smooth.Exterior.outside t)
  apply Measurable.of_eval
  intro f
  apply evaluate (U := Recovery.Smooth.Exterior.outside t) (f := Reference.translate i f.val)
  intro x hx
  rw [Reference.translate,SchwartzMap.compSubConstCLM_apply]
  refine f.property _ fun hm => hx ?_
  have he : Ball.origin i = fun j => (i j : ℝ) := by
    funext j
    simp [Ball.origin,Recovery.location]
  change ‖x - fun j => (i j:ℝ)‖ ≤ 1/2 at hm
  rw [← he] at hm
  have hz := norm_le_norm_sub_add (Ball.origin i) x
  rw [Ball.norm_origin,norm_sub_rev] at hz
  change (t:ℝ) ≤ ‖x‖
  linarith

private theorem fourth (p : ℕ) (V : Field 2 → A → ℝ) :
    (fun ω => root p V ω ^ 4) = fun ω => Variation V ω ^ (2*p) := by
  funext ω
  rw [root,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (pow_nonneg (variation_nonneg _ _) _),
    ← pow_mul,Nat.mul_comm]

theorem pair (hμ : ConformalLaw μ Δ) (hp : 0 < p) (ha : a ≤ 1/2)
    (hv : Tangent μ a φ V) {t : ℕ} {d J δ : ℝ} (hr : Remote μ d 1 J)
    (ht : 1 ≤ d*(t:ℝ)) (hd : 0 < δ) (he : d^J = δ^4)
    (i j : Site) (hij : (↑(t+1:ℕ):ℝ) ≤ ‖i - j‖) :
    (∫ ω, root p V (Meet.Restart.shift i ω) * root p V (Meet.Restart.shift j ω)
        ∂μ.toMeasure) ≤ 2 * R μ p V +
      3*δ^2*lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure ^ p := by
  rw [Nat.cast_add,Nat.cast_one,norm_sub_rev] at hij
  let f := root p V
  have hm := measurable_root hv p
  have hm' := hm.comp (Meet.Restart.measurable_shift (j-i))
  have hi := Meet.Restart.preserving hμ i
  have hj := Meet.Restart.preserving hμ (j-i)
  have ht' := transport hi (hm.mul hm')
  change (∫ ω, f (Meet.Restart.shift i ω) *
    f (Meet.Restart.shift (j-i) (Meet.Restart.shift i ω)) ∂μ.toMeasure) = _ at ht'
  have hshift (ω : Field 2) :
      Meet.Restart.shift (j-i) (Meet.Restart.shift i ω) = Meet.Restart.shift j ω := by
    change ω.comp ((Reference.translate i).comp (Reference.translate (j-i))) = _
    rw [← Reference.translate_add,add_comm i,sub_add_cancel]
    rfl
  simp only [hshift] at ht'
  have hfi : Integrable f μ.toMeasure := by
    obtain ⟨C,hC⟩ := hv.bounded
    refine (integrable_const (Real.sqrt (C^p))).mono' hm.aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f ω from Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (variation_nonneg _ _) (hC ω) p)
  have hf4 : Integrable (fun ω => f ω ^ 4) μ.toMeasure := by
    rw [fourth]
    exact integrable_power hv _
  have hl := pow_nonneg (lpNorm_nonneg (f := Variation V)
    (p := ↑(2*p:ℕ)) (μ := μ.toMeasure)) p
  have hh : (∫ ω, f ω ^ 4 ∂μ.toMeasure) =
      (lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure ^ p)^2 := by
    rw [fourth,← pow_mul,Nat.mul_comm p 2]
    exact moment_eq (by omega) hv
  have hg := inner_root ha hv p
  refine ht'.le.trans ((mixing hr ht hd he hl
    (hg.mono (information_mono fun _ hx => le_trans hx (by norm_num : (1:ℝ)/2 ≤ 1)) le_rfl)
    (hg.comp (outer_shift _ hij)) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    hfi (hj.integrable_comp_of_integrable hfi) hf4 (hj.integrable_comp_of_integrable hf4)
    hh.le ((transport hj (hm.pow_const 4)).trans hh).le).trans ?_)
  rw [show (∫ ω, (f ∘ Meet.Restart.shift (j-i)) ω ∂μ.toMeasure) =
    ∫ ω, f ω ∂μ.toMeasure from transport hj hm]
  unfold R f root
  simp only [sq,mul_assoc]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
