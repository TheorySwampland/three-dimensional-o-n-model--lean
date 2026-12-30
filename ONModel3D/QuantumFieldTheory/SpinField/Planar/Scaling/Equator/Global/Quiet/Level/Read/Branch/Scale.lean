module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Branch.Bound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the test before summing the preparation errors. Its dimension
gives a finite initial bound for the supremum of all scaled remainders.
The estimate at twice the scale then removes the dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Mix Real Set
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P Q X F : VonNeumannAlgebra H} {Ω x : H} {A B s : ℝ} {Y : H →L[ℂ] H}

theorem gain_bounded (hf : Factor F) (hfq : Apart F Q) (P : VonNeumannAlgebra H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : H, gain F P Q v ≤ C * ‖v‖^2 := by
  have hf' := hf
  obtain ⟨n,_,⟨e⟩⟩ := hf
  refine ⟨2*n,by positivity,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,gain_zero]
  have hn := norm_direction hv
  have he : factorEntropy (direction v) F ≤ (n:ℝ) := by
    obtain ⟨R,hR⟩ := Chart.exists_diagonal (direction v) e
    rw [hR.factor_eq,Spectrum.entropy,← Finset.sum_neg_distrib]
    have ht (i : Fin n) : -(R.weights (direction v) i * log (R.weights (direction v) i)) ≤ 1 := by
      have h := (R.ray i).weight_nonneg (direction v)
      rw [← neg_mul]
      exact (negMulLog_le_one_sub_self h).trans (sub_le_self _ h)
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  have h : mutualInfo (direction v) F Q - mutualInfo (direction v) F P ≤ 2*n := by
    linarith only [mutual_nonneg hn F P,hf'.mutual_le_twice hn hfq,he]
  rw [gain,value,value,← mul_sub,mul_comm (2*(n:ℝ))]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

variable [Nontrivial H]

theorem Branch.remainder (h : Branch M Ω P Q X B) (hx : Available M Ω x A)
    (hf : Factor F) (hF : F ≤ X) (hs : 1 ≤ s) (hy : Fit M Ω x A s Y) :
    s^2 * gain F P Q (x-Y Ω) ≤ 600*(B*A^3) := by
  let D : Set ℝ := {d | ∃ t : ℝ, 1 ≤ t ∧ ∃ Z, Fit M Ω x A t Z ∧ d = t^2 * gain F P Q (x-Z Ω)}
  have hm : s^2 * gain F P Q (x-Y Ω) ∈ D := ⟨s,hs,Y,hy,rfl⟩
  have h₀ := zero_le_one.trans hx.one
  have h₁ : A ≤ 2*A := by linarith only [h₀]
  obtain ⟨C,hC,hc⟩ := gain_bounded hf (h.separate hF) P
  have hb : BddAbove D := by
    refine ⟨C * (4*A^2),?_⟩
    rintro _ ⟨t,ht,Z,hz,rfl⟩
    refine (mul_le_mul_of_nonneg_left (hc _) (sq_nonneg t)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (scale_norm ht (norm_nonneg _) (hz.error.trans h₁)).1 hC
  have hi : sSup D ≤ sSup D / 2 + 300*(B*A^3) := by
    refine csSup_le ⟨_,hm⟩ ?_
    rintro _ ⟨t,ht,Z,hz,rfl⟩
    have ht' : 1 ≤ 2*t := by linarith only [ht]
    obtain ⟨W,hw⟩ := hx.at_scale _ ht'
    have ht₁ : (2*t)^2 * gain F P Q (x-W Ω) ≤ sSup D :=
      le_csSup hb ⟨_,ht',W,hw,rfl⟩
    have ht₂ := h.split hx.one ht hf hF (sub_mem hw.remote hz.remote)
      (hz.next_norm hx.one ht hw) (hz.difference ht hw) ((hw.next_error ht).trans h₁)
    have he : (x-W Ω)+(W-Z) Ω = x-Z Ω := by rw [sub_apply]; abel
    rw [he] at ht₂
    linarith only [ht₁,ht₂]
  exact (le_csSup hb hm).trans (by linarith only [hi])

theorem Branch.gain_scale (h : Branch M Ω P Q X B) (hx : Available M Ω x A)
    (hf : Factor F) (hF : F ≤ X) (hs : 1 ≤ s) (hv : s^3 * ‖x‖ ≤ A) :
    s^2 * gain F P Q x ≤ 1500*(B*A^3) := by
  obtain ⟨Y,hy⟩ := hx.at_scale s hs
  have h₀ := zero_le_one.trans hx.one
  have hn : ‖Y‖ ≤ exp (17*A*s^4) :=
    hy.norm.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [h₀]) (by positivity)))
  have ha : s^3 * ‖Y Ω‖ ≤ 2*A := by
    have h₁ := norm_sub_le x (x-Y Ω)
    rw [sub_sub_cancel] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (zero_le_one.trans hs) 3)).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add hv hy.error
  have ht := h.split hx.one hs hf hF hy.remote hn ha
    (hy.error.trans (show A ≤ 2*A by linarith only [h₀]))
  rw [sub_add_cancel] at ht
  linarith only [ht,h.remainder hx hf hF hs hy]

theorem Branch.charge (h : Branch M Ω P Q X B) (hx : Available M Ω x A) (hn : ‖x‖ = 1) :
    chargeAt x P Q X ≤ ENNReal.ofReal (1500*(B*A^3)) := by
  refine chargeAt_le fun F hf hF => ENNReal.ofReal_le_ofReal ?_
  have ht := h.gain_scale hx hf hF (s := 1) le_rfl (by rw [one_pow,one_mul,hn]; exact hx.one)
  rwa [one_pow,one_mul,gain_unit hn] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
