module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Envelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Refining between proportional and reciprocal radii costs only logarithmically many switches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

open Real

theorem count_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ n : ℕ, b/h ≤ 2*span (a*h) n ∧
      ((2*(n+1)+2*n):ℝ≥0∞) * ENNReal.ofReal (rate h) ≤ ENNReal.ofReal (h ^ ((5:ℝ)/4)) := by
  let R := fun h : ℝ => h ^ ((1:ℝ)/12)
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 0) := ht.rpow_const_nhds_zero (by norm_num)
  have hl : Tendsto (fun h : ℝ => log h*R h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  let D := 4*(log b - log a) + 6 * log 4
  have hu : Tendsto (fun h => D*R h - 8*(log h*R h)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hr.const_mul D).sub (hl.const_mul 8)
  have hw : Tendsto (fun h : ℝ => a*h*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (ht.const_mul a).mul ht
  have h₄ : 0 < log 4 := log_pos (by norm_num)
  filter_upwards [hu.eventually_le_const h₄,hw.eventually_le_const hb,self_mem_nhdsWithin]
    with h hh hle hpos
  have hp : 0 < h := hpos
  have h₁ : 1 ≤ b/h/(a*h) := by
    rw [one_le_div (by positivity),le_div_iff₀ hp]
    exact hle
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ) < 4)
  have hl' := Real.log_le_log (by positivity) hn
  rw [log_pow,log_div (by positivity) (by positivity),log_div hb.ne' hp.ne',
    log_mul ha.ne' hp.ne'] at hl'
  refine ⟨n+1,?_,?_⟩
  · rw [span]
    rw [div_lt_iff₀' (by positivity)] at hn'
    exact hn'.le.trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hm : (2*((n:ℝ)+1+1)+2*(n+1))*R h ≤ 1 := by
    apply le_of_mul_le_mul_right _ h₄
    unfold D at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hl' (by unfold R; positivity : 0 ≤ R h)]
  have he : rate h = R h * h ^ ((5:ℝ)/4) := by
    unfold rate R
    rw [← Real.rpow_add hp]
    norm_num
  rw [he,ENNReal.ofReal_mul (by unfold R; positivity),← mul_assoc]
  have hc := ENNReal.ofReal_le_ofReal hm
  have hcast : (2*((n:ℝ)+1+1)+2*(n+1)) = ((2*(n+1+1)+2*(n+1):ℕ):ℝ) := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),hcast,ENNReal.ofReal_natCast] at hc
  exact mul_le_of_le_one_left (by positivity) (by push_cast at hc ⊢; exact hc)

theorem wedge (N : Network G) (hs : RateStraight G) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ P Q Z, Changes (above 0) (right (a*h) (b/h) (C*h))
      (rear (C*h)) P Q Z → fare G P Q Z ≤ ENNReal.ofReal (h ^ ((5:ℝ)/4)) := by
  filter_upwards [local_step N hs (by positivity : 0 < 8*C),count_bound ha hb,
    self_mem_nhdsWithin] with h ht hn hp
  intro P Q Z d
  have hh : 0 < h := hp
  obtain ⟨n,hs',he⟩ := hn
  rw [mul_assoc] at ht
  exact (slab N (mul_pos ha hh) (mul_pos hC hh) ht hs' d).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
