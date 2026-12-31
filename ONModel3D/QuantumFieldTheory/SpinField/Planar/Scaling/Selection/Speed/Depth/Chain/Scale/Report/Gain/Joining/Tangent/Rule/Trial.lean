module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Rule.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Rule.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Rule.Change
import Mathlib.Tactic.Positivity

/-! Trial contraction for the actual finite lookup on a real
stationary family. The smoothing radius is fixed before the auxiliary
windows, the slope and the compact approximation. The stencil power
is fixed even when the field dimension varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Rule

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Normalize (Slot)
open UniqueCFT.Report (Law)
open Draw (Stable variation)

open Selection.Letter.Packet.Field (Trial Variation signed)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain

variable {A I : Type} [Fintype A] [Fintype I]
    {Δ ζ lo M b₀ : ℝ} {R : Tag.Vector I → Law A}
    {e : Tag.Gain} {freq K : ℝ}

set_option maxHeartbeats 2000000 in
theorem trial (hΔ : Δ < 3/4) (hζ : 0 < ζ) (hl : 0 ≤ Δ+ζ) (hu : Δ+ζ ≤ 1)
    (ψ : RealTest) (f : I → RealTest) (hs : Stable (Tag.channel e R freq) K)
    (hlo : 0 < lo) (hi : ℝ) (hM : 0 ≤ M) (hb₀ : 0 < b₀) (b₁ D : ℝ) :
    ∃ t₀ > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ {J : Type} [Fintype J] (g : J → RealTest),
      let F := Normalize.table J t (Tag.channel e R freq)
      ∀ L ≥ (0:ℝ), (∀ a, Noise.Control (fun x => (F x).mass a) L ∧
        ∀ x, ‖fderiv ℝ (fun y => (F y).mass a) x‖ ≤ L) →
      ∀ V ≥ (0:ℝ), ∃ H > (0:ℝ), ∃ χ > (0:ℝ), ∃ τ > (0:ℝ),
      ∀ {T : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}, Lookup.Approximation F L H χ T →
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
        ∀ {μ : FieldLaw 2} {h δ : ℝ} {U : Reader (A × Tag.Bits)}
          {φ : Group3 →* Equiv.Perm (A × Tag.Bits)},
          Stress.ConformalLaw μ h → Sphere.Positive μ h →
          Block.Profile μ h (Δ+ζ) φ U δ lo hi M → Block.Precise μ ψ f g m z t D U b₀ b₁ V τ →
          Trial μ h (Lookup.channel ψ f g m z T) φ U δ := by
  obtain ⟨t₀,ht₀,hc⟩ := center hs (mul_pos hlo hb₀) (b₁^2*M) D
  refine ⟨t₀,ht₀,?_⟩
  intro t ht ht' J _ g F L _ hF V hV
  obtain ⟨ξ,hξ,hcenter⟩ := hc t ht ht' J
  obtain ⟨H,hH,χ,hχ,τ,hτ,u,hu',htau,hux,htransfer⟩ :=
    transfer (mul_pos hlo hb₀) (hi*b₁) (b₁^2*M) hξ ht hV hF
  refine ⟨H,hH,χ,hχ,τ,hτ,?_⟩
  intro T hT
  obtain ⟨B,hB,hd⟩ := hT.smooth
  obtain ⟨_,hstable⟩ := hT.stable
  obtain ⟨W,hW⟩ := Block.weights ψ f g
  filter_upwards [Block.fit (A := A) hζ hl hu hlo hi hM hu' hτ hb₀ b₁ ψ f g,
    Noise.decay (A × Tag.Bits) (Tag.Slot I J) B |W| hΔ (by norm_num : (0:ℝ) < 1/8)] with m hf hn
  intro z μ h δ U φ hμ hp hpr hr P Q hP hQ hnP hnQ
  have htest := hf hμ hp hpr hr P Q hP hQ hnP hnQ
  have hsP := Block.measurable_signal ψ f g m z P
  have hsQ := Block.measurable_signal ψ f g m z Q
  let E := ∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hbase : Block.Fit μ (Block.signal ψ f g m z P) (Block.signal ψ f g m z Q)
      (lo*b₀) (hi*b₁) (b₁^2*M) E ξ t D V τ := by
    obtain ⟨a,ha,b,hb,he,hx,hz⟩ := htest
    exact ⟨a,ha,b,hb,he,⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right hux hE)⟩,hz⟩
  obtain ⟨hv,hbound⟩ := hcenter hE hsP hsQ htau hbase
  have hfin := htransfer hT hE htest hv hbound
  let w := Restart.Mask.coefficient m (Tag.menu ψ f) g
  let j : Tag.Slot I J → Fin 2 := Stair.color J Prod.snd
  have hw (d : Tag.Slot I J) (i : ↥(box m)) : |Noise.scaled m w z d i| ≤ Noise.height |W| Δ m := by
    have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Noise.scaled,abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_right ((hW m d _ i.property).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) hz
  have hm : Measurable fun ω => variation (T (Block.signal ψ f g m z P ω))
      (T (Block.signal ψ f g m z Q ω))^2 := by
    refine Measurable.pow_const (Finset.measurable_sum _ fun a _ => ?_) _
    exact ((((hd a).diff.continuous.measurable).comp hsP).sub
      (((hd a).diff.continuous.measurable).comp hsQ)).abs
  have hb := sample hμ P Q (Noise.scaled m w z) (Tag.mark ∘ j) hd
    (by unfold Noise.height; positivity) hw (fun _ _ => (Tag.abs_mark ..).le) hn
  unfold w j at hb
  simp only [expected,output] at hb
  exact hb hm (integrable μ hstable hsP hsQ) hfin

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
