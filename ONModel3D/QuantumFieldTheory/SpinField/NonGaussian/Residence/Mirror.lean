module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Harmonic
import MaximalCorrelation.TwoBlock

/-! A coordinate mirror between the double charge at zero and the
two simple legs. Each of the two Wick products on the reflected side
is bounded by the square of the same axial value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram Bridge
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection signedPermutation)

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β
local notation "G" => spinTwoPoint μ
local notation "g" => Threshold.axial μ
local notation "K" => Charge.axial μ

private theorem reflected_leg (i : Fin 3) {p q : Site} {h r : ℕ}
    (hp : (h:ℤ) + r ≤ 2 * p i) (hq : (h:ℤ) + r ≤ 2 * q i) :
    G ((Normal.axis i).mirror h p - q) ≤ g r := by
  refine (Threshold.twoPoint_le_axial Threshold.free_boundary _ i).trans
    (Threshold.axial_antitone Threshold.free_boundary ?_)
  rw [Pi.sub_apply,Normal.axis_mirror,axisReflection,Function.update_self]
  omega

private theorem reflected_fourPoint (i : Fin 3) {p q : Site} {h r : ℕ}
    (hp : (h:ℤ) + r ≤ 2 * p i) (hq : (h:ℤ) + r ≤ 2 * q i) :
    fourPoint μ p q ((Normal.axis i).mirror h p) ((Normal.axis i).mirror h q) ≤
      2 * g r ^ 2 := by
  have h := deficit_nonneg (Threshold.beta_pos (β := β)).le p q
    ((Normal.axis i).mirror h p) ((Normal.axis i).mirror h q)
  unfold Bridge.deficit at h
  refine (sub_nonneg.mp h).trans ?_
  rw [two_mul,sq]
  have hn := Threshold.axial_nonneg (Threshold.free_boundary (β := β)) r
  have hm (x : Site) : 0 ≤ G x := Threshold.twoPoint_nonneg Threshold.free_boundary _
  exact add_le_add
    (mul_le_mul (reflected_leg i hp hp) (reflected_leg i hq hq) (hm _) hn)
    (mul_le_mul (reflected_leg i hq hp) (reflected_leg i hp hq) (hm _) hn)

theorem mirror_bound (i : Fin 3) {p q : Site} {h r : ℕ}
    (hp : (h:ℤ) + r ≤ 2 * p i) (hq : (h:ℤ) + r ≤ 2 * q i) :
    fourPoint μ 0 0 p q ≤ 2 * Real.sqrt (K h) * g r := by
  have hν := Threshold.free_boundary (β := β)
  have hr := (Threshold.reflected hν).1
  let n := Normal.axis i
  have hm : ({p,q} : Set Site) ⊆ {z | (h:ℤ) ≤ n.ht z} := by
    rintro z (rfl | (rfl : z = q))
    · change (h:ℤ) ≤ 2 * z i
      omega
    · change (h:ℤ) ≤ 2 * z i
      omega
  have h0 : Set.MapsTo (n.mirror h) ({0,0} : Set Site) {z | (h:ℤ) ≤ n.ht z} := by
    rw [Set.insert_eq_of_mem (Set.mem_singleton _)]
    rintro z (rfl : z = 0)
    change (h:ℤ) ≤ n.ht (n.mirror h 0)
    rw [n.ht_mirror,map_zero]
    omega
  have hc := (n.mirror_positive hr h).covariance_sq_le_of_opposite
    (n.mirror_preserving hr h) (n.mirror_involutive h)
    (Set.finite_singleton q |>.insert p) hm (Set.finite_singleton 0 |>.insert 0) h0
    (harmonic_local μ p q) (harmonic_local μ 0 0)
  change covariance (harmonic p q) (harmonic 0 0) (μ).toMeasure ^ 2 ≤
    covariance (harmonic p q) (harmonic (n.mirror h p) (n.mirror h q)) (μ).toMeasure *
      covariance (harmonic 0 0) (harmonic (n.mirror h 0) (n.mirror h 0)) (μ).toMeasure at hc
  have he : n.mirror h 0 = Pi.single i (h:ℤ) := by
    rw [show n = Normal.axis i from rfl, Normal.axis_mirror,axisReflection]
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  rw [covariance_harmonic hν,covariance_harmonic hν,he,harmonic_diag,harmonic_diag,
    Charge.covariance_realHarmonic hν,zero_sub,Charge.kernel_neg hν,
    Charge.axial_eq hν,fourPoint_swap μ p q 0 0] at hc
  have hk := Charge.axial_nonneg hν h
  have hg := Threshold.axial_nonneg hν r
  have hupper := mul_le_mul_of_nonneg_right
    (reflected_fourPoint (β := β) i hp hq) hk
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hk]
  have hnon := mul_nonneg (sq_nonneg (g r)) hk
  dsimp only [n] at hc
  linarith only [hc,hupper,hnon]

theorem fourPoint_neg (p q : Site) :
    fourPoint μ 0 0 (-p) (-q) = fourPoint μ 0 0 p q := by
  have hc := (Threshold.reflected (Threshold.free_boundary (β := β))).1.cubic
    (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl)
  have he : signedPermutation (Equiv.refl _) (fun _ => -1) = (fun z : Site => -z) := by
    funext z i
    simp [signedPermutation]
  rw [he] at hc
  let F (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ 0) * XY.point (σ 0) / (XY.point (σ p) * XY.point (σ q)))
  have hf : Continuous F := by
    unfold F
    apply XY.continuous_re.comp
    fun_prop
  have hi := integral_map hc.aemeasurable hf.aestronglyMeasurable
  rw [hc.map_eq] at hi
  simpa only [fourPoint,F,Function.comp_apply,neg_zero] using hi.symm

theorem signed_mirror_bound (i : Fin 3) {p q : Site} {h r : ℕ} {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hp : (h:ℤ) + r ≤ 2 * (s * p i)) (hq : (h:ℤ) + r ≤ 2 * (s * q i)) :
    fourPoint μ 0 0 p q ≤ 2 * Real.sqrt (K h) * g r := by
  rcases hs with rfl | rfl
  · simp only [one_mul] at hp hq
    exact mirror_bound i hp hq
  · rw [← fourPoint_neg]
    simp only [neg_one_mul] at hp hq
    exact mirror_bound i hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
