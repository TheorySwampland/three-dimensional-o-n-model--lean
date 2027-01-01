module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Tail

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Label.Share
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two coherent perturbations are admissible whenever the original vector has the preparation rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label


open Filter MeasureTheory Set Real
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open Corner.Linear (cost FiniteAt)
open Corner.Mix (Admissible Together reading label share twice copy pair pair_sq)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w Ω : H} {p q a b s t : ℝ}

open Corner.Mix (reading_nonneg label_bound reading_smul)
open Corner.Approx (Rate)
variable [CompleteSpace H] {M : VonNeumannAlgebra H}

theorem admissible (h : Corner.Approx.Rate M x Ω) (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (ht : t ∈ Icc (-1:ℝ) 1) : Admissible M (Ω + (t:ℂ) • x) Ω := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  suffices h₁ : Corner.Approx.Rate M (Ω + (t:ℂ) • x) Ω from (h₁.ready hm hΩ).1
  obtain ⟨C,hC,hp⟩ := h
  refine ⟨C+1,by positivity,fun n hn => ?_⟩
  obtain ⟨Y,hY,hy,he⟩ := hp n hn
  have ha : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_nonneg ha
  have hs : ‖(t:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,norm_eq_abs]; exact abs_le.mpr ht
  refine ⟨1+(t:ℂ) • Y,add_mem (one_mem _) (M.commutant.toStarSubalgebra.smul_mem hY _),?_,?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_one,norm_smul,add_mul,one_mul,exp_add]
    have h₁ := mul_le_of_le_one_left (norm_nonneg Y) hs
    have h₂ := one_le_exp (show 0 ≤ C*n by positivity)
    have h₃ : 2 ≤ exp n := by linarith only [add_one_le_exp (n:ℝ),ha]
    linarith only [h₁,hy,h₂,mul_le_mul_of_nonneg_left h₃ (exp_pos (C*n)).le]
  rw [_root_.add_apply,one_apply_eq_self,_root_.smul_apply,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans
    (he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (Nat.cast_nonneg _)))

theorem reading_le (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (hx : ‖x‖ = 1) (he : ⟪Ω,x⟫_ℂ = 0) (h : Corner.Approx.Rate M x Ω)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    Corner.Mix.reading M (Ω+(t:ℂ) • x) Ω ≤ 2*(t^2*Corner.Mix.reading M x Ω)+2*binary t := by
  have h₁ := admissible h hm hΩ (show t ∈ Icc (-1:ℝ) 1 from ⟨by linarith only [ht.1],ht.2⟩)
  have h₂ := admissible h hm hΩ (show -t ∈ Icc (-1:ℝ) 1 by
    constructor <;> linarith only [ht.1,ht.2])
  rw [Complex.ofReal_neg,neg_smul,← sub_eq_add_neg] at h₂
  have h₀ : Admissible M Ω Ω := by
    simpa only [one_apply_eq_self] using Corner.Approx.prepared hΩ (one_mem M.commutant)
  have hr := sqrt_pos.mpr (show (0:ℝ) < 2 from two_pos)
  have hp : Together M (Ω+(t:ℂ) • x) (Ω-(t:ℂ) • x) (((√2:ℝ):ℂ) • Ω)
      (((√2:ℝ):ℂ) • ((t:ℂ) • x)) := fun a _ => Read.Mix.pair_sum _ _ a
  have hb := hp.balance hm hΩ h₁ h₂ (h₀.smul hr) (((h.ready hm hΩ).1.smul ht.1).smul hr)
  rw [reading_smul _ _ _ hr,reading_smul _ _ _ hr,reading_smul _ _ _ ht.1,
    Real.sq_sqrt zero_le_two,Blend.vacuum_reading _ hΩ] at hb
  linarith only [hb,reading_nonneg M (Ω-(t:ℂ) • x) hΩ,
    (label_bound M (((√2:ℝ):ℂ) • Ω) (((√2:ℝ):ℂ) • ((t:ℂ) • x))).1,
    label_le (M := M) hΩ hx he ht.1.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label
end
