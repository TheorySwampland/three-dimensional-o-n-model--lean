module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded continuous function of finitely many magnetic sums is close to a
polynomial in the sixth moment of every larger free cube. The complexity
depends only on the function, the bound of the weights and the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory
open Fold (polynomial scale)
open Displacement.Approximation (Values Poly fit_continuous)
open Displacement.Odd (sixth)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {m r : ℕ}

theorem continuous_values (r : ℕ) (w : Fin m → Site → ℝ) (c : Fin m → Fin 2) :
    Continuous (values r w c) :=
  continuous_pi fun _ => Signal.continuous_field _ _ _

theorem values_dependsOn (r : ℕ) (w : Fin m → Site → ℝ) (c : Fin m → Fin 2) :
    DependsOn (values r w c) (box (3*r) : Set Site) :=
  fun _ _ h => funext fun _ => Signal.field_dependsOn _ _ _ h

private theorem exp_norm {ρ : ℝ} (y : Values m) :
    Real.exp (ρ * ‖y‖^2) ≤ 1 + ∑ j, Real.exp (ρ * (y j)^2) := by
  have hs : ∀ j, 0 ≤ Real.exp (ρ * (y j)^2) := fun _ => (Real.exp_pos _).le
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have : y = 0 := Subsingleton.elim _ _
    simp [this]
  · obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖y i‖) Finset.univ_nonempty
    have he : ‖y‖ = ‖y i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _))
      (norm_le_pi_norm y i)
    rw [he,Real.norm_eq_abs,sq_abs]
    linarith [Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)]

private theorem integral_norm (hν : Row β ν) {B : ℝ} (hB : 0 ≤ B) (hr : 1 ≤ r)
    {w : Fin m → Site → ℝ} (c : Fin m → Fin 2)
    (hw : ∀ j x, |w j x| ≤ B / scale ν (3*r)) {k : ℕ} (hk : box (3*r) ⊆ box k) :
    (∫ σ, Real.exp (Signal.rate (27*B^2) * ‖values r w c σ‖^2) ∂(freeCube β k).toMeasure) ≤
      1 + 2*m := by
  let ρ := Signal.rate (27*B^2)
  have hc := continuous_values r w c
  have hi {g : SpinConfiguration 2 → ℝ} (hg : Continuous g) :
      Integrable g (freeCube β k).toMeasure :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (j : Fin m) : Continuous fun σ => Real.exp (ρ * (values r w c σ j)^2) := by
    have := (continuous_apply j).comp hc
    fun_prop
  have hb (j : Fin m) :
      (∫ σ, Real.exp (ρ * (values r w c σ j)^2) ∂(freeCube β k).toMeasure) ≤ 2 := by
    refine (Signal.integral_exp_sq_of_box hν (ℓ := ((3*r:ℕ):ℝ)) (x₀ := 0) (s := box (3*r))
      (by exact_mod_cast (by omega : 1 ≤ 3*r)) hB (fun x hx => ?_) (fun x _ => ?_) (c j)).2 k hk
    · rwa [sub_zero,Nat.floor_natCast]
    · rw [Nat.floor_natCast,← div_eq_mul_inv]
      exact hw j x
  refine (integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun σ => exp_norm _).trans ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hi (hj j)),
    integral_finsetSum _ fun j _ => hi (hj j)]
  have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hb j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
  linarith

theorem replace {f : Values m → ℝ} (hf : Continuous f) (hu : ∀ y, |f y| ≤ 1)
    (c : Fin m → Fin 2) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ r : ℕ, 1 ≤ r → ∀ w : Fin m → Site → ℝ, (∀ j x, |w j x| ≤ B / scale ν (3*r)) →
        ∃ Y ∈ polynomial ν n r, ∀ k : ℕ, box (3*r) ⊆ box k →
          sixth (freeCube β k) (fun σ => f (values r w c σ) - Y σ) ≤ δ^6 := by
  let ρ := Signal.rate (27*B^2)
  have hρ : 0 < ρ := Signal.rate_pos _
  have hm : (1:ℝ) ≤ 1 + 2*m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm₀ : (0:ℝ) < 1 + 2*m := zero_lt_one.trans_le hm
  obtain ⟨p,hp⟩ := fit_continuous hf hu (ρ/6) (by positivity) (δ/(1+2*m)) (by positivity)
  obtain ⟨n,hn⟩ := defined B p
  refine ⟨n,fun β ν hν r hr w hw => ⟨_,hn ν r w c hw,fun k hk => ?_⟩⟩
  have hc := continuous_values r w c
  have hq : Continuous fun σ => MvPolynomial.eval (values r w c σ) p :=
    (MvPolynomial.continuous_eval p).comp hc
  have hi {g : SpinConfiguration 2 → ℝ} (hg : Continuous g) :
      Integrable g (freeCube β k).toMeasure :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle (σ : SpinConfiguration 2) :
      |f (values r w c σ) - MvPolynomial.eval (values r w c σ) p|^6 ≤
        (δ/(1+2*m))^6 * Real.exp (ρ * ‖values r w c σ‖^2) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (hp _) 6).trans_eq ?_
    rw [mul_pow,← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  unfold sixth
  refine (integral_mono (hi (((hf.comp hc).sub hq).abs.pow 6)) (hi (by fun_prop)) hle).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_norm hν hB hr c hw hk) (by positivity)).trans ?_
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_self_pow₀ hm (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
