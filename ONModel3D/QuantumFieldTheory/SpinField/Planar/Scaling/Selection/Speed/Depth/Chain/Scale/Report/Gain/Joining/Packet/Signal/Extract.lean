module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Penalty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Precise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Extract four moment bounds and integrability on a general law from the expected cost of a measurable selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


theorem part {p q : Field 2 → ℝ} (hp : Integrable p μ.toMeasure)
    (hi : (∫ ω, p ω ∂μ.toMeasure) ≤ 1) (hq : Measurable q)
    (hn : ∀ ω, 0 ≤ q ω) (hD : 0 < D) (h : ∀ ω, q ω / D ≤ p ω) :
    Integrable q μ.toMeasure ∧ (∫ ω, q ω ∂μ.toMeasure) ≤ D := by
  have hle (ω) : q ω ≤ p ω * D := (div_le_iff₀ hD).mp (h ω)
  have hm := hp.mul_const D
  have hq' := hm.mono' hq.aestronglyMeasurable
    (.of_forall fun ω => (Real.norm_of_nonneg (hn ω)).trans_le (hle ω))
  refine ⟨hq',(integral_mono hq' hm hle).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hD.le hi

theorem extract {M : (Slot (Option I × Fin 2) J → ℝ) → Slot (Option I × Fin 2) J → ℝ}
    (hD : 0 < D) (ht : 0 < t) (hV : 0 < V) (hτ : 0 < τ)
    (hb : b ∈ Set.Icc b₀ b₁) (hm : Measurable M)
    (hs : Continuous (signal ψ f g m z U)) :
    let X := fun ω => b⁻¹ • signal ψ f g m z U ω
    let p := fun ω => penalty D t V τ (X ω) (M (X ω))
    Integrable p μ.toMeasure → (∫ ω, p ω ∂μ.toMeasure) ≤ 1 →
      Response.Block.Precise μ ψ f g m z t D U b₀ b₁ V τ := by
  intro X p hp hi
  let Z := M ∘ X
  have hx : Measurable X := (hs.const_smul b⁻¹).measurable
  have hz : Measurable Z := hm.comp hx
  have he (ω) :
      Normalize.power (Z ω) / D ≤ p ω ∧ ‖Z ω‖^4 / V ≤ p ω ∧
      (Normalize.energy (Z ω) - 1)^2 / (t^2)^2 ≤ p ω ∧
      ‖X ω-Z ω‖^2 / (τ/4) ≤ p ω := by
    have h₁ := div_nonneg (Normalize.power_nonneg (Z ω)) hD.le
    have h₂ := div_nonneg (sq_nonneg (Normalize.energy (Z ω)-1)) (sq_nonneg (t^2))
    have h₃ := div_nonneg (pow_nonneg (norm_nonneg (Z ω)) 4) hV.le
    have h₄ : 0 ≤ 4*‖X ω-Z ω‖^2/τ := by positivity
    have hh : p ω = Normalize.power (Z ω)/D +
        (Normalize.energy (Z ω)-1)^2/(t^2)^2 + ‖Z ω‖^4/V + 4*‖X ω-Z ω‖^2/τ := rfl
    rw [show ‖X ω-Z ω‖^2 / (τ/4) = 4 * ‖X ω-Z ω‖^2 / τ by ring]
    exact ⟨by linarith only [hh,h₂,h₃,h₄],by linarith only [hh,h₁,h₂,h₄],
      by linarith only [hh,h₁,h₃,h₄],by linarith only [hh,h₁,h₂,h₃]⟩
  have h₁ : Measurable (fun ω => Normalize.power (Z ω)) :=
    Finset.measurable_sum _ fun _ _ => ((measurable_pi_apply _).comp hz).pow_const 2
  have h₂ : Measurable (fun ω => Normalize.energy (Z ω)) :=
    (Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
      ((measurable_pi_apply _).comp hz).pow_const 2).div_const _
  obtain ⟨ha,ha'⟩ := part hp hi h₁ (fun ω => Normalize.power_nonneg _) hD (fun ω => (he ω).1)
  obtain ⟨hv,hv'⟩ := part hp hi (hz.norm.pow_const 4) (fun _ => by positivity)
    hV (fun ω => (he ω).2.1)
  obtain ⟨hE,hE'⟩ := part hp hi ((h₂.sub measurable_const).pow_const 2)
    (fun _ => sq_nonneg _) (by positivity : 0 < (t^2)^2) (fun ω => (he ω).2.2.1)
  exact ⟨b,hb,Z,hz,ha,ha',hv,hv',hE,hE',part hp hi ((hx.sub hz).norm.pow_const 2)
    (fun _ => sq_nonneg _) (by positivity : 0 < τ/4) (fun ω => (he ω).2.2.2)⟩

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
