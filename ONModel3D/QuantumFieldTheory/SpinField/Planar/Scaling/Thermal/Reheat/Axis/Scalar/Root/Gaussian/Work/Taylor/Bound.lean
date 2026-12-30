module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Locate

/-! A common sixth-moment bound for a thermal report with moving weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

open Grid.Net (variancePrice capacity reach)
open Response.Root (Weight Bounded raw)
open Contact (ScalarTest)

variable {b : Length.Band} {r : ℕ} {X : Observable} {L B c B' M ℓ K : ℝ}

/-- Uniform sixth moments under the local free laws as well as the full thermal law. -/
structure Reading (b : Length.Band) (r : ℕ) (X : Observable) (B : ℝ) : Prop where
  scalar : ScalarTest (box r) X
  centered : (∫ σ, X σ ∂(XY.freeState b).toMeasure) = 0
  moment : ∀ μ, Gaussian.Update.Input b r μ → lpNorm X 6 μ.toMeasure ≤ B

theorem Reading.smul (h : Reading b r X B) (hc : 0 ≤ c) (hb : c * B ≤ B') :
    Reading b r (c • X) B' := by
  refine ⟨⟨h.scalar.continuous.const_smul _,fun O σ => congrArg (c * ·) (h.scalar.invariant O σ),
    fun σ τ he => congrArg (c * ·) (h.scalar.support he)⟩,?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,h.centered,mul_zero]
  intro μ hμ
  rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (h.moment μ hμ) hc).trans hb

theorem raw_reading (W : Grid.Window) (H : Grid.Marks) {k : ℕ} (hk : 4 ≤ (k : ℝ))
    (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K)
    {V : Grid.Net.Public H → Weight (Grid.Net.Index k M)}
    (hw : ∀ ω, Response.Root.Bounded (Grid.Net.table W (XY.freeState b) H k ℓ M ω) M L (V ω))
    (hm : ∀ n i u, Measurable fun ω => V ω n i u) :
    let P := Grid.Net.plan W (XY.freeState b) H k ℓ M
    let a := Signal.rate (variancePrice W k)
    let B := max 2 (variancePrice W k)
    Reading b (reach ℓ M) (raw (XY.freeState b) ℓ M K P.law P.data V)
      (K * ℓ⁻¹ ^ 3 * (3 * (L / 4096) * Grid.momentPrice a B (capacity k) 6 * M ^ 24)) := by
  intro P a B
  have hk' : 1 ≤ (k:ℝ) := by linarith only [hk]
  have hB : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)
  obtain ⟨hX,hc⟩ := test hk' hM hL hw hm K
  refine ⟨hX,hc,fun μ hμ => ?_⟩
  have hs (ω : Grid.Net.Public H) (u : Grid.Net.Index k M × Fin 2) :
      Posterior.Controlled (XY.freeState b) a B ((P.data ω).signal u) :=
    controlled_channel W b _ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _
  have hu (ω : Grid.Net.Public H) (u : Grid.Net.Index k M × Fin 2) :
      Posterior.Controlled μ a B ((P.data ω).signal u) := by
    rcases hμ with rfl|⟨Λ,hΛ,rfl⟩
    · exact hs ω u
    exact Volume.controlled_channel W b hΛ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _
  have he := Volume.average_bound (p := 6) P.law (Signal.rate_pos _) hB hM hL (by norm_num)
    (Grid.Net.channels hk' hM) hK (by linarith only [hℓ] : 0 < ℓ)
    (Grid.Net.measurable_table W (XY.freeState b) H k ℓ M) hw hm hs
    (fun ω i _ _ => controlled_channel W b _ hk hℓ (H.range ω.2.2 i).2 _ _ _ _) hu
  simpa only [Nat.cast_ofNat] using! he.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor
end
