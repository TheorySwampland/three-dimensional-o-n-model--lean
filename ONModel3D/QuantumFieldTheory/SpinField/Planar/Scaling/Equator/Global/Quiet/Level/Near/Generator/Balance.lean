module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import Mathlib.Tactic.Ring

/-! Modular balance at a vector whose reflection is a different
preparation on the same disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology InnerProductSpace Real
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {x y Ω : H} {a b s : ℝ}
    (J : Conjugation H) (hj : J.act x = y) (hv : J.act Ω = Ω)

include hj hv

theorem reflection_score (hh : J.image M = N) (hs : 0 < s) :
    score M (expect x) (expect Ω) s ≤ score N (expect y) (expect Ω) s := by
  refine ciSup_le fun X => ?_
  have hm : J.push X.val ∈ N := hh ▸ J.push_mem_image X.property
  refine le_trans (le_of_eq ?_) (le_ciSup (Relative.bounded N y Ω hs) ⟨_,hm⟩)
  rw [Relative.score_term,Relative.score_term,← hj]
  have he : ⟪J.act x,J.push X.val (J.act x)⟫_ℂ = ⟪X.val x,x⟫_ℂ := by
    rw [J.push_apply,J.twice,J.inner_eq]
  change _ = 2 * (⟪J.act x,J.push X.val (J.act x)⟫_ℂ).re -
    (s * ‖J.push X.val (J.act x)‖^2 + ‖star (J.push X.val) Ω‖^2)
  rw [he,← J.push_star,J.push_apply,J.push_apply,J.twice,hv,J.act.norm_map,J.act.norm_map,
    ← inner_conj_symm,Complex.conj_re]

theorem reflected (hh : J.image M = N) :
    relative M (expect x) (expect Ω) = relative N (expect y) (expect Ω) := by
  have hh' : J.image N = M := by rw [← hh,J.image_twice]
  have hj' : J.act y = x := by rw [← hj,J.twice]
  unfold UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.relative UniqueCFT.Entropy.Kosaki.entropyIntegral
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [integrand,integrand,le_antisymm (reflection_score J hj hv hh hs) (reflection_score J hj' hv hh' hs)]

theorem opposite (hm : J.image M = M.commutant) (hq : Prepares M Ω y b) :
    Prepares M.commutant Ω x b := by
  intro k hk
  obtain ⟨Y,hY,hn,he⟩ := hq k hk
  rw [← hm] at hY
  rw [VonNeumannAlgebra.commutant_commutant]
  refine ⟨J.push Y,J.mem_image.mp hY,(J.push_norm_le _).trans hn,?_⟩
  rw [J.push_apply,hv,← J.twice x,← map_sub,J.act.norm_map,hj]
  exact he

theorem balance (hm : J.image M = M.commutant)
    (h : StandardAt M Ω) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hp : Prepares M Ω x a)
    (hq : Prepares M Ω y b) {D : H} {d : ℝ}
    (hd : HasDerivAt (fun t => motion (standard h.1 h.2) t x) D 0)
    (he : ⟪x,D⟫_ℂ = Complex.I * d) :
    relative M (expect x) (expect Ω) - relative M (expect y) (expect Ω) = 2*π*d := by
  have hj' : J.act y = x := by rw [← hj,J.twice]
  rw [reflected J hj' hv hm]
  exact MirrorCap.Balance.balance h hΩ hx hp (opposite J hj hv hm hq) hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator
