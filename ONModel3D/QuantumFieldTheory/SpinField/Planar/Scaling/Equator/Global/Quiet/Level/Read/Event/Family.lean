module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite collection of branches with arbitrary commuting
partners. On the complementary system the same inequality runs in
the opposite direction, allowing a quantum record to be read once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event

open Mix MeasureTheory Set
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P Q R : VonNeumannAlgebra H} {x : H} {ι : Type*} [Fintype ι] {u : ι → H}
    {n : ℕ} {t : ℝ}

omit [CompleteSpace H] in
private theorem mass_expect (x : H) (X : H →L[ℂ] H) :
    ‖x‖^2 * (expect (direction x) X).re = (expect x X).re := by
  have he : (‖x‖:ℂ) • direction x = x := by
    by_cases hx : x = 0
    · simp [hx]
    exact smul_inv_smul₀ (by exact_mod_cast (norm_ne_zero_iff.mpr hx)) _
  have hw := expect_smul ‖x‖ (direction x) X
  rw [he,← Complex.ofReal_pow] at hw
  rw [hw,Complex.re_ofReal_mul]

private def rate (e : Chart F n) (P : VonNeumannAlgebra H) (x : H) (t : ℝ) : ℝ :=
  ‖x‖^2 * integrand (score (join F P) (expect (direction x)) (e.average (expect (direction x)))) t

private theorem rate_eq (e : Chart F n) (hn : n ≠ 0) (hf : Factor F) (hd : Apart F P) (x : H) :
    IntegrableOn (rate e P x) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), rate e P x t) =
      value F P x - entropy F x + ‖x‖^2 * Real.log n := by
  rw [entropy_eq hf]
  by_cases hx : x = 0
  · have he : rate e P 0 = fun _ => 0 := by ext; simp [rate]
    simp [hx,he,value_zero]
  obtain ⟨hi,hr⟩ := identify e hn (norm_direction hx) hd
  refine ⟨hi.const_mul _,?_⟩
  unfold rate
  rw [integral_const_mul]
  change ‖x‖^2 * relative (join F P) (expect (direction x)) (e.average (expect (direction x))) = _
  rw [hr,value,mul_add,mul_sub]

private theorem test_eq (e : Chart F n) (x : H) (a : H →L[ℂ] H) (t : ℝ) :
    ‖x‖^2 * (2 * (expect (direction x) a).re -
      (t * (expect (direction x) (star a * a)).re +
        (e.average (expect (direction x)) (a * star a)).re)) =
    2 * (expect x a).re - (t * (expect x (star a * a)).re + (expect x (e.erase (a * star a))).re) := by
  change ‖x‖^2 * (2 * (expect (direction x) a).re -
    (t * (expect (direction x) (star a * a)).re +
      (expect (direction x) (e.erase (a * star a))).re)) = _
  rw [mul_sub,mul_add,mul_left_comm _ 2,mul_left_comm _ t,mass_expect,mass_expect,mass_expect]

private theorem rates (h : Resolves (join F P) x u) (e : Chart F n) (hn : n ≠ 0)
    (hd : Apart F P) (ht : 0 < t) : rate e P x t ≤ ∑ i, rate e P (u i) t := by
  simp only [rate,integrand,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← h.norm]
  refine sub_le_sub ?_ le_rfl
  rw [score,Real.mul_iSup_of_nonneg (sq_nonneg ‖x‖)]
  refine ciSup_le fun a => ?_
  rw [test_eq,h _ a.property,h _ (mul_mem (star_mem a.property) a.property),
    h _ (le_join_right _ _ (e.erase_mem hn hd (mul_mem a.property (star_mem a.property))))]
  simp only [Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← test_eq]
  exact mul_le_mul_of_nonneg_left (lower e hn (direction (u i)) ht a) (sq_nonneg _)

theorem Resolves.conditional (h : Resolves (join F P) x u) (hf : Factor F) (hd : Apart F P) :
    ∑ i, (entropy F (u i) - value F P (u i)) ≤ entropy F x - value F P x := by
  obtain ⟨n,hn,⟨e⟩⟩ := id hf
  have hi (z : H) := (rate_eq e hn hf hd z).1
  have he : (∫ t in Ioi (0:ℝ), rate e P x t) ≤
      ∫ t in Ioi (0:ℝ), ∑ i, rate e P (u i) t := by
    refine integral_mono_ae (hi x) (integrable_finsetSum _ fun i _ => hi (u i)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact rates h e hn hd ht
  rw [integral_finsetSum _ (fun i _ => hi (u i))] at he
  simp only [fun z => (rate_eq e hn hf hd z).2,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← h.norm] at he
  rw [Finset.sum_sub_distrib]
  linarith only [he]

theorem purify (hf : Factor F) (hd : Apart F P) (x : H) :
    value F P x + value F (cap P F) x = 2 * entropy F x := by
  rw [entropy_eq hf,value,value,← mul_add,mul_left_comm 2]
  by_cases hx : x = 0
  · simp [hx]
  rw [hf.purification (norm_direction hx) hd.symm]

theorem record (hf : Factor F) (hq : Apart F Q) (hr : Apart F R) (hpr : P ≤ R)
    (h : Resolves (join F Q) x u) (h' : Resolves (join F (cap R F)) x u) :
    gain F P Q x ≤ gain F P R x + ∑ i, gain F P Q (u i) := by
  have h₁ := h.conditional hf hq
  have h₂ := h'.conditional hf (cap_apart R F).symm
  have h₃ (z : H) : value F (cap R F) z = 2 * entropy F z - value F R z :=
    eq_sub_of_add_eq' (purify hf hr z)
  have h₄ := Finset.sum_nonneg (s := Finset.univ) fun i _ => gain_nonneg hf hpr hr (u i)
  simp only [h₃,gain,Finset.sum_sub_distrib,← Finset.mul_sum] at h₁ h₂ h₄ ⊢
  linarith only [h₁,h₂,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event
end
