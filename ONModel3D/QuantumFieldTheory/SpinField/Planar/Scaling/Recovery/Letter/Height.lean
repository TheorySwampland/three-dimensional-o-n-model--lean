module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent near-cell heights from a two-sided shell estimate.
The number of bands and the error tolerance are chosen before the
cell partition. The precision threshold may depend on its size. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open Block.Band (Offered margin)
open scoped ENNReal Topology

private theorem small {ξ a : ℝ} (hξ : 0 < ξ)
    (h : let E := ENNReal.ofReal (ξ^2/12)
         ENNReal.ofReal (a^2) ≤ 2 * (E + E + E) * 2) : a ≤ ξ := by
  have he : ENNReal.ofReal (a^2) ≤ ENNReal.ofReal (ξ^2) := by
    refine h.trans_eq ?_
    conv_rhs => rw [show ξ^2 = 12*(ξ^2/12) by ring,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12)]
    norm_num
    ring
  have hs := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ξ)).mp he
  exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_pos hξ))

theorem estimate {ν : Grid.Law} (ha : Ramp.Shell.Average ν) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (n : ℕ) (ε : ℝ), 0 < n ∧ 0 < ε ∧ ∀ (I : Type) [Fintype I],
      ∀ᶠ m : ℝ in atTop, ∀ᶠ L : ℕ in atTop,
        ∀ {c v : Site} {J : Finset Site} {C : Near × I → Finset Site}
          {tag : Near × I → Bool}, J ∈ Block.pinsets v → Test n c L v C tag →
        ∀ f : (Near → I → unitInterval) → ℝ, Gap.Report.Test f 2 →
          (∀ e, ENNReal.ofReal (f e ^ 2) ≤ 2 * (ENNReal.ofReal ε +
            Block.Band.info ν c L v J false (panel C tag m e false) +
            Block.Band.info ν c L v J true (panel C tag m e true))) →
          (∫ e, f e ∂Measure.pi fun _ : Near => (volume : Measure (I → unitInterval))) ≤ ξ := by
  obtain ⟨n,hn,h⟩ := ha
  have hp : 0 < ξ^2 / 12 := by positivity
  refine ⟨n,_,hn,hp,fun I _ => ?_⟩
  obtain ⟨δ,M,hd,hM,hl,hv⟩ := choose_span (Near × I)
  obtain ⟨K,_,hk⟩ := h M (by linarith) (margin n) (Block.Band.margin_pos _)
  have ht : Tendsto (fun m : ℝ => K / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop 1,hk,ht.eventually_le_const hp] with m hm hB he
  have hw : Tendsto Block.width atTop atTop :=
    tendsto_atTop_mono (fun L => by change L ≤ 2*L+1; omega) tendsto_id
  filter_upwards [eventually_ge_atTop 1,hw.eventually hB] with L hL hA
  intro c v J C tag hJ hT f hf hg
  refine small hξ (hT.square hJ hL hm hd hM hl hv ?_ hf hg)
  intro y σ q hq N h1 h2 P Q R S hP hQ hr hR hs hS a b d Y hL hY
  exact (hA y σ q hq N h1 h2 P Q R S hP hQ hr hR hs hS a b d Y hL hY).trans
    (ENNReal.ofReal_le_ofReal he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
