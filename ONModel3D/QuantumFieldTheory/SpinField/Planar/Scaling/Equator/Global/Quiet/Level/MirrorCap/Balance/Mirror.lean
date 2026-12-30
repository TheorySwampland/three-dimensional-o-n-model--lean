module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import Mathlib.Tactic.Ring

/-! The same reflection transports the preparation and the variational
relative entropy. This converts the balance formula to a difference
between two geometric regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Level.Relative (Slot Regular)
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {x Ω : H} {a b s : ℝ}
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open Refined.Dual (prepared_tendsto prepared_finite)

variable (J : Conjugation H) (hj : J.act x = x) (hv : J.act Ω = Ω)

include hj hv

theorem score_le (hh : J.image M = N) (hs : 0 < s) :
    score M (expect x) (expect Ω) s ≤ score N (expect x) (expect Ω) s := by
  refine ciSup_le fun X => ?_
  have hm : J.push X.val ∈ N := hh ▸ J.push_mem_image X.property
  refine le_trans (le_of_eq ?_) (le_ciSup (Relative.bounded N x Ω hs) ⟨_,hm⟩)
  rw [Relative.score_term,Relative.score_term]
  have he : ⟪x,J.push X.val x⟫_ℂ = ⟪X.val x,x⟫_ℂ := by
    rw [J.push_apply,hj,← J.inner_eq x (X.val x),hj]
  change _ = 2 * (⟪x,J.push X.val x⟫_ℂ).re -
    (s * ‖J.push X.val x‖^2 + ‖star (J.push X.val) Ω‖^2)
  rw [he,← J.push_star,J.push_apply,J.push_apply,hj,hv,J.act.norm_map,J.act.norm_map,
    ← inner_conj_symm,Complex.conj_re]

theorem reflected (hh : J.image M = N) :
    relative M (expect x) (expect Ω) = relative N (expect x) (expect Ω) := by
  have hh' : J.image N = M := by rw [← hh,J.image_twice]
  unfold UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.relative UniqueCFT.Entropy.Kosaki.entropyIntegral
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [integrand,integrand,le_antisymm (score_le J hj hv hh hs) (score_le J hj hv hh' hs)]

theorem prepare_other (hm : J.image M = N.commutant) (hq : Prepares N Ω x b) :
    Prepares M.commutant Ω x b := by
  intro k hk
  obtain ⟨Y,hY,hn,he⟩ := hq k hk
  rw [← hm] at hY
  rw [VonNeumannAlgebra.commutant_commutant]
  refine ⟨J.push Y,J.mem_image.mp hY,(J.push_norm_le _).trans hn,?_⟩
  rw [J.push_apply,hv,← hj,← map_sub,J.act.norm_map]
  exact he

theorem difference (hm : J.image M = N.commutant) (hn : J.image N = M.commutant)
    (h : StandardAt M Ω) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hp : Prepares M Ω x a)
    (hq : Prepares N Ω x b) {D : H} {d : ℝ}
    (hd : HasDerivAt (fun t => motion (standard h.1 h.2) t x) D 0)
    (he : ⟪x,D⟫_ℂ = Complex.I * d) :
    relative M (expect x) (expect Ω) - relative N (expect x) (expect Ω) = 2*π*d := by
  rw [reflected J hj hv hn]
  exact balance h hΩ hx hp (prepare_other J hj hv hm hq) hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance
