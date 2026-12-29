module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant.Fourth.Bound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! The longitudinal reading along a compact affine tilt has a quadratic
expansion controlled by the fourth cumulant on the whole segment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical Set

private theorem difference_le {F G : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ t, HasDerivAt F (G t) t) (hb : ∀ t ∈ Icc (-1:ℝ) 0, |G t| ≤ D)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) : |F t-F 0| ≤ D := by
  have hm := (convex_Icc (-1:ℝ) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => (Real.norm_eq_abs _).trans_le (hb t ht))
    (show (0:ℝ) ∈ Icc (-1:ℝ) 0 by norm_num) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonpos ht.2] at hm
  exact hm.trans (mul_le_of_le_one_right hD (neg_le.mp ht.1))

private theorem quadratic_error {F G H J : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ∀ t, HasDerivAt F (G t) t) (hG : ∀ t, HasDerivAt G (H t) t)
    (hH : ∀ t, HasDerivAt H (J t) t) (hJ : ∀ t ∈ Icc (-1:ℝ) 0, |J t| ≤ D) :
    |F (-1) - (F 0 - G 0 + H 0 / 2)| ≤ D := by
  let P (t : ℝ) := F t - (F 0 + t*G 0 + t^2*H 0/2)
  let Q (t : ℝ) := G t - (G 0 + t*H 0)
  have hQ (t : ℝ) : HasDerivAt Q (H t-H 0) t := by
    simpa only [Q,Pi.sub_def,one_mul] using
      (hG t).sub (((hasDerivAt_id' t).mul_const (H 0)).const_add (G 0))
  have hQb (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) : |Q t| ≤ D := by
    simpa only [Q,zero_mul,add_zero,sub_self,sub_zero] using
      difference_le hD hQ (fun t ht => difference_le hD hH hJ ht) ht
  have hP (t : ℝ) : HasDerivAt P (Q t) t := by
    refine ((hF t).sub ((((hasDerivAt_id' t).mul_const (G 0)).const_add (F 0)).add
      ((((hasDerivAt_id' t).pow 2).mul_const (H 0)).div_const 2))).congr_deriv ?_
    dsimp only [Q]
    simp only [Nat.cast_ofNat]
    ring
  have hs := difference_le hD hP hQb (t := -1) (by norm_num)
  have he : P (-1) - P 0 = F (-1) - (F 0 - G 0 + H 0 / 2) := by
    dsimp only [P]
    ring
  rwa [he] at hs

private theorem cumulant_rotate (Q : FieldLaw 2) (q f u : RealTest) :
    Probe.cumulant Q q u u f = Probe.cumulant Q q f u u := by
  have h₃ : Probe.rawMoment Q q [u,u,f] = Probe.rawMoment Q q [f,u,u] :=
    Probe.rawMoment_perm Q q (List.perm_append_comm (l₁ := [u,u]) (l₂ := [f]))
  have h₂ : Probe.rawMoment Q q [u,f] = Probe.rawMoment Q q [f,u] :=
    Probe.rawMoment_perm Q q (List.perm_append_comm (l₁ := [u]) (l₂ := [f]))
  simp only [Probe.cumulant,h₃,h₂]
  ring

theorem affine :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : FieldLaw 2} {q f u : RealTest} {R A B : ℝ},
      FirstZero.RegularLaw Q → Collision.Window q → Collision.Window f → Collision.Window u →
      1 ≤ R → 0 < A → 0 < B → (Collision.moment Q [f] [f]).re ≤ A^2 →
      (Collision.moment Q [u] [u]).re ≤ B^2 →
      (∀ t ∈ Icc (-1:ℝ) 0, Collision.Window (q+t • u) ∧
        (Collision.moment Q [q+t • u] [q+t • u]).re ≤ R^2 ∧ 1 ≤ Probe.partition Q (q+t • u)) →
      |Probe.mean Q (q-u) f -
        (Probe.mean Q q f - Probe.covariance Q q f u + Probe.cumulant Q q f u u / 2)| ≤
        K*R^4*A*B^3 := by
  obtain ⟨K,hK,hb⟩ := Probe.fourthCumulant_bound
  refine ⟨K+1,by positivity,fun {Q q f u R A B} hr hq hf hu hR hA hB hf₂ hu₂ hline => ?_⟩
  have hJ (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) :
      |Probe.fourthCumulant Q (q+t • u) u u u f| ≤ (K+1)*R^4*A*B^3 := by
    obtain ⟨hw,h₂,hZ⟩ := hline t ht
    calc
      _ ≤ K*R^4*B*B*B*A := hb hr hw hu hu hu hf h₂ hu₂ hu₂ hu₂ hf₂ hR hB hB hB hA hZ
      _ = K*R^4*A*B^3 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one
  have ht := quadratic_error (by positivity : 0 ≤ (K+1)*R^4*A*B^3)
    (fun t => Probe.mean_deriv_compact (g := f) hr hq.1 hu.1 t)
    (fun t => Probe.covariance_deriv_compact (g := u) (k := f) hr hq.1 hu.1 t)
    (fun t => Probe.cumulant_deriv_compact (f := u) (g := u) (k := f) hr hq.1 hu.1 t) hJ
  simpa only [neg_smul,one_smul,zero_smul,add_zero,← sub_eq_add_neg,
    Probe.covariance_comm Q q u f,cumulant_rotate Q q f u] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
