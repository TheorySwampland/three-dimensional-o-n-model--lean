module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Band
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential decay of all word coefficients gives a pointwise joint spectral bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open MeasureTheory Filter Set Real
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open scoped Topology ComplexConjugate

variable {X : Type*} [TopologicalSpace X]

/-- The positive spectral multiplier sampled at integer heat length. -/
def weight (c g : C(X, ℝ)) (N : ℕ) : C(X, ℂ) :=
  ⟨fun z => (c z : ℂ) * Complex.exp (-((N : ℂ) * (g z : ℂ))), by fun_prop⟩

theorem weight_real (c g : C(X, ℝ)) (N : ℕ) (z : X) :
    weight c g N z = ((c z * exp (-(N : ℝ) * g z) : ℝ) : ℂ) := by
  change (c z : ℂ) * Complex.exp (-((N : ℂ) * (g z : ℂ))) = _
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast,
    neg_mul]

private def realMap (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem quadratic_sq (ρ : Cone.Rep X H) (f : C(X, ℂ)) (v : H) :
    (inner ℂ v (ρ (star f * f) v)).re = ‖ρ f v‖^2 := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem quadratic_nonneg (ρ : Cone.Rep X H) (v : H) (f : C(X, ℝ))
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ (inner ℂ v (ρ (realMap f) v)).re := by
  let g := realMap ⟨fun x => Real.sqrt (f x), f.continuous.sqrt⟩
  have he : realMap f = star g * g := by
    apply ContinuousMap.ext
    intro x
    change (f x : ℂ) = conj (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf x)]
  rw [he, quadratic_sq]
  exact sq_nonneg _

private theorem quadratic_le (ρ : Cone.Rep X H) (v : H) (f : C(X, ℂ)) (g : C(X, ℝ))
    (h : ∀ x, ‖f x‖^2 ≤ g x) : ‖ρ f v‖^2 ≤ (inner ℂ v (ρ (realMap g) v)).re := by
  let d : C(X, ℝ) := ⟨fun x => g x - ‖f x‖^2, by fun_prop⟩
  have he : realMap d = realMap g - star f * f := by
    apply ContinuousMap.ext
    intro x
    change ((g x - ‖f x‖^2 : ℝ) : ℂ) = (g x : ℂ) - conj (f x) * f x
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.conj_mul']
  have hp := quadratic_nonneg ρ v d (fun x => sub_nonneg.mpr (h x))
  rw [he, map_sub, sub_apply, inner_sub_right, Complex.sub_re, quadratic_sq] at hp
  exact sub_nonneg.mp hp

theorem of_decay {ν : Grid.Law} {t : Fin 3} {L : Spectrum.Layer ν t H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (J : Spectrum.Joint L K) {R b : ℝ} (c g : C(J.band R, ℝ)) (hc : ∀ z, 0 ≤ c z)
    (h : ∀ w, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ‖inner ℂ (L.V w) (J.repLow R (weight c g N) (L.V w))‖ ≤ C * exp (-(N : ℝ) * b))
    (z : J.band R) (hz : exp (-(R^(-(1/4 : ℝ)))) < J.level z) (hcz : 0 < c z) :
    b ≤ g z := by
  by_contra hb
  obtain ⟨ℓ, hzℓ, hℓb⟩ := exists_between (lt_of_not_ge hb)
  let cut : ℝ := exp (-(R^(-(1/4 : ℝ))))
  let k : ℝ := c z / 2
  have hk : 0 < k := half_pos hcz
  let W : Set (J.band R) := {x | ℓ ≤ g x} ∪ {x | c x ≤ k}
  let B : Set K := {y | J.level y ≤ cut} ∪ Subtype.val '' W
  have hW : IsClosed W :=
    (isClosed_le continuous_const g.continuous).union (isClosed_le c.continuous continuous_const)
  have hB : IsClosed B :=
    (isClosed_le J.level.continuous continuous_const).union ((J.band_closed R).isClosedMap_subtypeVal _ hW)
  have hnot : (z : K) ∉ B := by
    rintro (hy | ⟨x, hx, he⟩)
    · exact hz.not_ge hy
    · have hzx : x = z := Subtype.ext he
      subst x
      rcases hx with hx | hx
      · exact hzℓ.not_ge hx
      · change c z ≤ c z / 2 at hx
        linarith only [hcz, hx]
  obtain ⟨φ, hφ, hφz, h01⟩ := exists_continuous_zero_one_of_isClosed hB
    (isClosed_singleton (x := (z : K))) (disjoint_singleton_right.mpr hnot)
  let f : C(K, ℂ) := realMap ⟨fun y => Real.sqrt k * φ y, continuous_const.mul φ.continuous⟩
  let F : C(J.band R, ℂ) := f.comp ⟨Subtype.val, continuous_subtypeVal⟩
  have hvan (y : K) (hy : y ∉ J.band R) : f y = 0 := by
    have hy' : J.level y ≤ cut := (lt_of_not_ge hy).le
    have hz' : φ y = 0 := hφ (Or.inl hy')
    change ((Real.sqrt k * φ y : ℝ) : ℂ) = 0
    rw [hz', mul_zero, Complex.ofReal_zero]
  have hrep : J.repLow R F = J.rep f := by
    change Spectrum.Region.restrict J.rep (J.band_closed R) F = J.rep f
    rw [Spectrum.Region.restrict_eq _ _ (fun _ => rfl : ∀ x : J.band R, f x = F x),
      ← Spectrum.Region.commute, Spectrum.Region.range_restriction _ _ hvan]
  let G (N : ℕ) : C(J.band R, ℝ) :=
    ⟨fun x => exp ((N : ℝ) * ℓ) * (c x * exp (-(N : ℝ) * g x)), by fun_prop⟩
  have hpoint (N : ℕ) (x : J.band R) : ‖F x‖^2 ≤ G N x := by
    by_cases hzero : φ (x : K) = 0
    · have hF : F x = 0 := by
        change ((Real.sqrt k * φ (x : K) : ℝ) : ℂ) = 0
        rw [hzero, mul_zero, Complex.ofReal_zero]
      rw [hF, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (exp_pos _).le (mul_nonneg (hc x) (exp_pos _).le)
    · have hout : x ∉ W := fun hx => hzero (hφ (Or.inr ⟨x, hx, rfl⟩))
      have hxg : g x < ℓ := lt_of_not_ge (fun hx => hout (Or.inl hx))
      have hxc : k < c x := lt_of_not_ge (fun hx => hout (Or.inr hx))
      have hsmall : ‖F x‖^2 ≤ k := by
        change ‖((Real.sqrt k * φ (x : K) : ℝ) : ℂ)‖^2 ≤ k
        rw [Complex.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h01 _).1),
          mul_pow, Real.sq_sqrt hk.le]
        exact mul_le_of_le_one_right hk.le (pow_le_one₀ (h01 _).1 (h01 _).2)
      have hexp : 1 ≤ exp ((N : ℝ) * ℓ) * exp (-(N : ℝ) * g x) := by
        rw [← exp_add, one_le_exp_iff]
        have hN := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hxg.le)
        linarith only [hN]
      refine hsmall.trans (hxc.le.trans ?_)
      change c x ≤ exp ((N : ℝ) * ℓ) * (c x * exp (-(N : ℝ) * g x))
      rw [← mul_left_comm (c x)]
      exact le_mul_of_one_le_right (hc x) hexp
  have hG (N : ℕ) : realMap (G N) = (exp ((N : ℝ) * ℓ) : ℂ) • weight c g N := by
    apply ContinuousMap.ext
    intro x
    change ((exp ((N : ℝ) * ℓ) * (c x * exp (-(N : ℝ) * g x)) : ℝ) : ℂ) =
      (exp ((N : ℝ) * ℓ) : ℂ) * weight c g N x
    rw [Complex.ofReal_mul, weight_real]
  have hzeroRep : J.rep f = 0 := by
    apply ContinuousLinearMap.ext_on L.dense
    rintro _ ⟨w, rfl⟩
    change J.rep f (L.V w) = 0
    rw [← hrep]
    obtain ⟨C, hC⟩ := h w
    have hlim : Tendsto (fun N : ℕ => C * exp (-(N : ℝ) * (b-ℓ))) atTop (𝓝 0) := by
      have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hℓb)
      have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hN)
      simpa only [Function.comp_apply, mul_zero, neg_mul] using he.const_mul C
    have hzle : ‖J.repLow R F (L.V w)‖^2 ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hC] with N hN
      have hquad := quadratic_le (J.repLow R) (L.V w) F (G N) (hpoint N)
      rw [hG, map_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul] at hquad
      calc
        _ ≤ exp ((N : ℝ) * ℓ) * (inner ℂ (L.V w) (J.repLow R (weight c g N) (L.V w))).re :=
          hquad
        _ ≤ exp ((N : ℝ) * ℓ) * ‖inner ℂ (L.V w) (J.repLow R (weight c g N) (L.V w))‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (exp_pos _).le
        _ ≤ exp ((N : ℝ) * ℓ) * (C * exp (-(N : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left hN (exp_pos _).le
        _ = C * exp (-(N : ℝ) * (b-ℓ)) := by
          rw [mul_left_comm, ← exp_add]
          congr 2
          ring
    exact norm_eq_zero.mp ((sq_nonpos_iff _).mp hzle)
  have hz0 := DFunLike.congr_fun (J.faithful (hzeroRep.trans (map_zero J.rep).symm)) (z : K)
  have hφz' : φ (z : K) = 1 := hφz (Set.mem_singleton _)
  change ((Real.sqrt k * φ (z : K) : ℝ) : ℂ) = 0 at hz0
  rw [hφz', mul_one] at hz0
  exact (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne') hz0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
