module

public import ONModel3D.StatisticalMechanics.LeeYang.TimeLine
public import ONModel3D.StatisticalMechanics.LeeYang.Initial

/-! The monic collision criterion controls the unnormalized leading
coefficients. The same normalization appears twice, so its sign is
immaterial, continuity/cone-heat.md, lines 76–87 and 121–122. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open Polynomial
open MvPolynomial (affineLineRestriction)

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P : MvPolynomial ι ℝ}
    {s : ι} {a b : ι → ℝ} {v : E → ι → ℝ} {η τ : ℝ}

theorem timeLine_splits (d : ℕ) (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η τ : ℝ)
    (P : MvPolynomial ι ℝ) (a : ι → ℝ)
    (h : ∀ᶠ t in 𝓝[<] τ, Strict (evolve d s b v η t P) b) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), (specialize (timeLine d s b v η τ P a) t).Splits := by
  have ht : Tendsto (fun u : ℝ => τ + u) (𝓝[<] 0) (𝓝[<] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [add_zero] using
        (tendsto_const_nhds (x := τ)).add (show Tendsto (fun u : ℝ => u) (𝓝[<] 0) (𝓝 0)
          from tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact add_lt_of_neg_right τ hu
  filter_upwards [ht.eventually h] with u hu
  rw [specialize_timeLine]
  exact (hu.1.2 a).C_mul _

theorem time_sign (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (he : MvPolynomial.eval b P ≠ 0)
    (hb : b s = 0) (hv : ∀ i, v i s = 0)
    (h : ∀ᶠ t in 𝓝[<] τ, Strict (evolve d s b v η t P) b)
    (ht : (evolve d s b v η τ P).HyperbolicAt b)
    {n : ℕ} (hn : (affineLineRestriction a b (evolve d s b v η τ P)).rootMultiplicity 0 = n+2) :
    0 ≤ MvPolynomial.eval b (part (evolve d s b v η τ P) a (n+2)) *
      (-(a s ^ 2) * MvPolynomial.eval b (wave b v η (part (evolve d s b v η τ P) a (n+2)))) := by
  have hu := evolve_homogeneous s b v η τ hd hP
  have hh := (le_multiplicity_iff hu ht a (n+2)).mp hn.ge
  have h0 : X^(n+2) ∣ specialize (timeLine d s b v η τ P a) 0 := by
    rw [specialize_timeLine,add_zero]
    exact dvd_mul_of_dvd_right hh _
  have h1 : X^n ∣ variation (timeLine d s b v η τ P a) := by
    rw [variation_timeLine hP hb hv]
    exact dvd_mul_of_dvd_right (dvd_step hu ht hb hh v η) _
  have hw := collision_sign (monic_timeLine hd hP he hb v η τ a) h0 h1
    (timeLine_splits d s b v η τ P a h)
  rw [specialize_timeLine,add_zero,variation_timeLine hP hb hv,coeff_C_mul,coeff_C_mul,
    coeff_step _ _ _ _ _ hb,← eval_part,mul_mul_mul_comm,← sq] at hw
  exact nonneg_of_mul_nonneg_right hw (sq_pos_of_ne_zero (inv_ne_zero he))

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
