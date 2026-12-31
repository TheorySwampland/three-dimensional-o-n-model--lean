module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two losses decay at different rates. Keeping them separate
lets the probe approximation use any enclosing boxes growing to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Letter
open scoped Classical

variable {W : Reader (A × Tag.Bits)} {j : Fin 2} {f ψ : RealTest} {S : Finset Site}
    {w : Site → ℝ} {m : ℕ} {C K c p : ℝ}

open QFTInfra.Foundation (Point)
variable [MeasurableSpace (A × Tag.Bits)] [MeasurableSingletonClass (A × Tag.Bits)]

theorem scalar (hc : Stress.ConformalLaw μ h) (hprobe : Probes μ h ψ)
    (he : h < p) (hp : p ≤ 1) (hC : 0 ≤ C) (hc' : 0 < c)
    {X : Field 2 → ℝ} (hx : Measurable X) (hX : MemLp X 2 μ.toMeasure)
    (hr : ∀ i : Site, |∫ ω, X ω * X (Meet.Restart.shift i ω) ∂μ.toMeasure| ≤ C / (1+‖i‖)^(2*p))
    (hb : ∀ ω, X ω = (W.law ω).mean (Tag.mark j) - c * ω (componentTest j ψ))
    (hf : HasCompactSupport ⇑f) {V : Set (Point 2)} (hs : tsupport ⇑f ⊆ V) :
    Reading μ (fun n => fine h n W) (componentTest j f) V := by
  obtain ⟨S,w,m,K,hK,hm,hw,hl⟩ := hprobe j f hf
  let B (n : ℕ) := K^2*(width (m n):ℝ)^(2*h-3)
  let Z (n : ℕ) := loss h n X (S n) (w n)
  let Y (n : ℕ) (ω : Field 2) := leg h n ψ j (S n) (w n) ω - ω (componentTest j f)
  have hi (n : ℕ) := (loss_mem hc n hX (S n) (w n)).integrable_sq
  refine ⟨S,fun n => read c j (S n) (w n),
    fun n ω => 3*c⁻¹^2*(B n + Z n ω^2) + 3*(Y n ω)^2,
    fun _ => read_depends ..,fun _ _ => read_mem ..,?_,?_⟩
  · filter_upwards [hw] with n hn
    exact ⟨fun i hi => hs (hn.2.1 i hi),
      (((integrable_const (B n)).add (hi n)).const_mul _).add
        (hn.2.2.integrable_sq.const_mul _),
      fun ω => hn.1.error n hc' ω hb _⟩
  have hB : Tendsto B atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (show 0 < 3-2*h by linarith only [he,hp])).comp hm).const_mul
      (K^2)
    simpa only [Function.comp_apply,neg_sub,mul_zero] using ht
  have hz : Tendsto (fun n => ∫ ω, (Z n ω)^2 ∂μ.toMeasure) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      ((tendsto_rpow_atTop (sub_pos.mpr he)).comp hm)
    refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
      ((tendsto_const_nhds (x := 26*K^2*C)).div_atTop ht)
    filter_upwards [hw] with n hn using hn.1.loss_bound hK hc n hp hC hx hX hr
  have hv := ((hB.add hz).const_mul (3*c⁻¹^2)).add (hl.const_mul 3)
  simp only [add_zero,mul_zero] at hv
  refine hv.congr' ?_
  filter_upwards [hw] with n hn
  have h₁ : Integrable (fun ω => Z n ω ^ 2) μ.toMeasure := hi n
  have h₂ : Integrable (fun ω => B n + Z n ω ^ 2) μ.toMeasure := (integrable_const _).add h₁
  have h₃ : Integrable (fun ω => Y n ω ^ 2) μ.toMeasure := hn.2.2.integrable_sq
  rw [integral_add (h₂.const_mul _) (h₃.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) h₁,integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
