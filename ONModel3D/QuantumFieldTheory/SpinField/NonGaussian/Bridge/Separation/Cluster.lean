module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! A neutral local charge against a dipole, xy-threshold/separation.md
(5)–(6). Both unit labels of the remote dipole are kept distinct, even
if their spatial locations coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram Dipole Arm
open XY (evaluation)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Finset Site} {C : ℝ}

theorem uniform_translation (hν : IsFreeBoundaryState β ν) (D : Finset Site) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, ∀ x, twoPoint ν (x-z) ≤ C * twoPoint ν x := by
  have he : ∀ᶠ x in cofinite, ∀ z ∈ D, twoPoint ν (x-z) / twoPoint ν x < 2 := by
    refine (eventually_all_finset D).mpr fun z _ => ?_
    simpa only [sub_eq_add_neg] using
      (shift hν (-z)).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  let s := {x | ∀ z ∈ D, twoPoint ν (x-z) / twoPoint ν x < 2}ᶜ
  have hs : s.Finite := he
  obtain ⟨B,hB⟩ := (hs.image (fun x => 1 / twoPoint ν x)).bddAbove
  refine ⟨max 2 B,lt_max_of_lt_left (by norm_num),fun z hz x => ?_⟩
  rw [← div_le_iff₀ (twoPoint_pos hν x)]
  by_cases hx : x ∈ s
  · refine le_max_of_le_right ((div_le_div_of_nonneg_right ?_ (twoPoint_pos hν x).le).trans
      (hB ⟨x,hx,rfl⟩))
    exact (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)
  exact le_max_of_le_left ((not_not.mp hx) z hz).le

private theorem remote_leg (hν : IsFreeBoundaryState β ν)
    (hc : ∀ z ∈ D, ∀ x, twoPoint ν (x-z) ≤ C * twoPoint ν x)
    (P R : List Site) (hp : ∀ z ∈ P, z ∈ D) (y : Site) :
    corr ν (evaluation y * labels R / labels P) ≤ P.length * (C * twoPoint ν y) := by
  let p := evaluation y * labels R / labels P
  have h := corr_leg hν p 1 y R P (div_one _)
  rw [corr_one,mul_one] at h
  refine h.trans ((legSum_mono (g := fun _ => C * twoPoint ν y) ?_).trans_eq
    (legSum_const _ _))
  intro z hz
  rw [one_mul,corr_dipole hν]
  exact (mul_le_of_le_one_left (twoPoint_nonneg hν _) (corr_le_one _ _)).trans (hc z (hp z hz) y)

private theorem upper (hν : IsFreeBoundaryState β ν)
    (hc : ∀ z ∈ D, ∀ x, twoPoint ν (x-z) ≤ C * twoPoint ν x)
    {p : XY.Charge Site} {P N : List Site} (he : p = labels P / labels N)
    (hp : ∀ z ∈ P, z ∈ D) (hn : ∀ z ∈ N, z ∈ D) (x y : Site) :
    corr ν (p * (evaluation x / evaluation y)) ≤ corr ν p * twoPoint ν (x-y) +
      (P.length:ℝ) * N.length * C^2 * twoPoint ν x * twoPoint ν y := by
  let q := p * (evaluation x / evaluation y)
  have hq : q / 1 = evaluation x * labels P / labels (y::N) := by
    rw [div_one,labels_cons]
    unfold q
    rw [he]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  have h := corr_leg hν q 1 x P (y::N) hq
  have hy : q * evaluation y / evaluation x = p := by
    rw [show q = p * (evaluation x / evaluation y) from rfl,mul_assoc,
      div_mul_cancel,mul_div_cancel_right]
  simp only [corr_one,mul_one,legSum_cons,hy,one_mul,corr_dipole hν] at h
  refine h.trans (add_le_add le_rfl ?_)
  let t := P.length * (C * twoPoint ν y)
  refine (legSum_mono (g := fun _ => t * (C * twoPoint ν x)) ?_).trans_eq ?_
  · intro z hz
    obtain ⟨R,_,hr⟩ := remove_label z hz
    have hr' : (q * evaluation z / evaluation x)⁻¹ = evaluation y * labels R / labels P := by
      unfold q
      rw [he,hr]
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul,ofMul_inv]
      abel
    rw [← corr_inv,hr']
    exact mul_le_mul (remote_leg hν hc P R hp y) (hc z (hn z hz) x) (twoPoint_nonneg hν _)
      ((corr_nonneg hν _).trans (remote_leg hν hc P R hp y))
  · rw [legSum_const]
    unfold t
    ring

theorem cluster (hν : IsFreeBoundaryState β ν)
    (hc : ∀ z ∈ D, ∀ x, twoPoint ν (x-z) ≤ C * twoPoint ν x)
    {p : XY.Charge Site} {P N : List Site} (he : p = labels P / labels N)
    (hp : ∀ z ∈ P, z ∈ D) (hn : ∀ z ∈ N, z ∈ D) (x y : Site) :
    |corr ν (p * (evaluation x / evaluation y)) - corr ν p * twoPoint ν (y-x)| ≤
      (P.length:ℝ) * N.length * C^2 * twoPoint ν x * twoPoint ν y := by
  have hs : twoPoint ν (x-y) = twoPoint ν (y-x) := by
    rw [← neg_sub y x]
    exact spinTwoPoint_neg (state_of_free hν).stationary _
  have hu := upper hν hc he hp hn x y
  have hv := upper hν hc he hp hn y x
  have hl := corr_ginibre hν p (evaluation x / evaluation y)
  rw [corr_dipole hν,div_eq_mul_inv p,inv_div] at hl
  rw [hs] at hl hu
  exact abs_le.mpr ⟨by linarith only [hl,hv],by linarith only [hu]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
