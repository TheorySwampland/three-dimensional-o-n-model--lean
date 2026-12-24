module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Domination
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Frequency
import ONModel3D.StatisticalMechanics.LeeYang.Result

/-! The transverse two-point function on a dyadic torus in a homogeneous
field, uniform-phase-diagram/ordering/bubble.md, lines 38–47. The zero
frequency gives the susceptibility and bounds all other Fourier
coefficients, and Gaussian domination applies off the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram PhaseDiagram.Periodic StatMech.FrontierA
open LayerBridge.Capacity (mean_const_mul mean_add abs_mean_le)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)

section Quotient

theorem continuous_pair {N : ℕ+} {T : Type} (x y : T) (a b : Fin N) :
    Continuous fun σ : T → Spin N => (σ x).val a * (σ y).val b :=
  (continuous_spin_coord x a).mul (continuous_spin_coord y b)

theorem abs_coord_le {N : ℕ+} (s : Spin N) (a : Fin N) : |s.val a| ≤ 1 := by
  have := PiLp.norm_apply_le s.val a
  rwa [norm_eq_of_mem_sphere] at this

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T)
  (e a : Fin N) (h : ℝ)

/-- The transverse two-point function between the origin and `x`. -/
def pair (x : T) : ℝ := mean (tilt β p e h) (fun σ => (σ 0).val a * (σ x).val a)

theorem mean_pair (x y : T) :
    mean (tilt β p e h) (fun σ => (σ x).val a * (σ y).val a) = pair β p e a h (y - x) := by
  have := mean_shift β p e h (continuous_pair (0 : T) (y - x) a a) x
  simp only [torusShift, add_zero, add_sub_cancel] at this
  exact this

theorem pair_neg (x : T) : pair β p e a h (-x) = pair β p e a h x := by
  have := mean_pair β p e a h x 0
  rw [zero_sub] at this
  rw [← this, pair]
  simp only [mul_comm]

theorem mean_finset_sum {ι : Type*} (s : Finset ι) {F : ι → (T → Spin N) → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    mean (tilt β p e h) (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, mean (tilt β p e h) (F i) := by
  simp only [← integral_fieldLaw_eq_mean]
  exact integral_finsetSum _ fun i _ => (hF i).integrable_of_hasCompactSupport (.of_compactSpace _)

variable {e a h}

theorem sum_pair (ha : a ≠ e) (hh : 0 < h) : ∑ x, pair β p e a h x = level β p e h / h := by
  rw [eq_div_iff hh.ne', mul_comm, ← ward β p ha hh.ne' 0]
  congr 1
  simp only [total, Finset.mul_sum]
  exact (mean_finset_sum β p e h _ fun x => continuous_pair 0 x a a).symm

theorem mean_transverse (ha : a ≠ e) (hh : 0 < h) (x : T) :
    mean (tilt β p e h) (fun σ => (σ x).val a) = 0 := by
  have hs := mean_transverse_total (h := h) β p ha hh.ne'
  unfold total at hs
  rw [mean_finset_sum β p e h _ fun x => continuous_spin_coord x a] at hs
  simp only [mean_coord β p e h _ a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at hs
  rw [mean_coord, hs]

theorem pair_nonneg (hβ : 0 ≤ β) (ha : a ≠ e) (hh : 0 < h) (x : T) :
    0 ≤ pair β p e a h x := by
  classical
  have := abs_covariance_le (I := T) (a := a) (j := e) (f := Pi.single 0 1) (g := Pi.single x 1)
    Prod.fst (target p) (J := fun _ => β) (fun _ => hβ) (fun _ k => if k = e then h else 0)
    (A := fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => rfl) ha
    (fun i => by by_cases hi : i = 0 <;> simp [hi])
    (fun i => by by_cases hi : i = x <;> simp [hi])
  dsimp only at this
  rw [tilt_eq_potential β p h ha] at this
  have hs (y : T) : projection (Pi.single y (1:ℝ) : T → ℝ) a =
      fun σ : T → Spin N => (σ y).val a := by
    funext σ
    simp [projection, Pi.single_apply]
  rw [hs, hs] at this
  have h2 := (abs_nonneg _).trans this
  rwa [covariance, mean_transverse β p ha hh, zero_mul, sub_zero] at h2

theorem abs_pair_le_one (x : T) : |pair β p e a h x| ≤ 1 := by
  refine abs_mean_le (continuous_tilt β p e h) (continuous_pair 0 x a a) fun σ => ?_
  rw [abs_mul]
  exact (mul_le_mul (abs_coord_le _ a) (abs_coord_le _ a) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

end Quotient

variable {N : ℕ+} {k : ℕ} {β : ℝ} {e a : Fin N} {h : ℝ}

theorem energy_single_eq (u : DyadicTorus k → ℝ) :
    energy (Pi.single a u : Fields N k) = isingTorusDirichlet u := energy_single a u

theorem mode_bound (hβ : 0 < β) (χ : Frequency k) (hχ : χ ≠ 0) :
    mean (tilt β (dyadicProjection k) e h) (modeSquare a χ) ≤
      Fintype.card (DyadicTorus k) / (β * isingTorusCharacterDispersion χ) := by
  have hc (f : DyadicTorus k → ℝ) :
      Continuous fun η : Config N k => isingTorusDirichletBilinear (component η a) f ^ 2 :=
    (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
      ((continuous_component a x).sub (continuous_component a (x + isingTorusStep i))).mul
        continuous_const).pow 2
  have hs (f : DyadicTorus k → ℝ) : mean (tilt β (dyadicProjection k) e h)
      (fun η => isingTorusDirichletBilinear (component η a) f ^ 2) ≤ isingTorusDirichlet f / β := by
    have := pairing_sq_le (e := e) (h := h) hβ (Pi.single a f : Fields N k)
    simpa only [pairing_single, energy_single] using this
  have he := add_le_add (hs (fun x => (χ x).re)) (hs (fun x => (χ x).im))
  rw [← mean_add _ (hc _) (hc _) (continuous_tilt _ _ _ _), ← add_div,
    isingTorusDirichlet_re_add_im_addChar] at he
  simp only [dirichlet_mode a χ, mean_const_mul] at he
  have hd := isingTorusCharacterDispersion_pos_of_ne_zero χ hχ
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp
  exact he.trans_eq (by field_simp)

/-- The mean square of a Fourier mode is the volume times a Fourier coefficient. -/
theorem mean_mode (χ : Frequency k) :
    ((mean (tilt β (dyadicProjection k) e h) (modeSquare a χ) : ℝ) : ℂ) =
      Fintype.card (DyadicTorus k) *
        finiteTorusFourierCoeff (pair β (dyadicProjection k) e a h) χ := by
  let G := pair β (dyadicProjection k) e a h
  have hr (z : DyadicTorus k) : (χ z).re = (χ (-z)).re := by
    rw [AddChar.map_neg_eq_conj, Complex.conj_re]
  have hi (z : DyadicTorus k) : (χ (-z)).im = -(χ z).im := by
    rw [AddChar.map_neg_eq_conj, Complex.conj_im]
  have hm : modeSquare a χ = fun η : Config N k =>
      ∑ x, ∑ y, (χ (y - x)).re * ((η x).val a * (η y).val a) := by
    funext η
    rw [modeSquare, finiteTorusFourierCoeff, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    simp only [component]
    ring
  have hv : mean (tilt β (dyadicProjection k) e h) (modeSquare a χ) =
      Fintype.card (DyadicTorus k) * ∑ z, (χ z).re * G z := by
    have hc (x y : DyadicTorus k) : Continuous fun η : Config N k =>
        (χ (y - x)).re * ((η x).val a * (η y).val a) :=
      continuous_const.mul (continuous_pair x y a a)
    rw [hm, mean_finset_sum _ _ _ _ _ fun x => continuous_finsetSum _ fun y _ => hc x y]
    rw [Finset.sum_congr rfl fun x _ => mean_finset_sum β (dyadicProjection k) e h Finset.univ
      fun y => hc x y]
    simp only [mean_const_mul, mean_pair]
    have hs (x : DyadicTorus k) :
        (∑ y, (χ (y - x)).re * pair β (dyadicProjection k) e a h (y - x)) =
          ∑ z, (χ z).re * G z :=
      Equiv.sum_comp (Equiv.subRight x) fun z => (χ z).re * G z
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have him : (∑ z, (χ z).im * G z) = 0 := by
    have hn : (∑ z, (χ z).im * G z) = -∑ z, (χ z).im * G z := by
      rw [← Finset.sum_neg_distrib,
        ← Equiv.sum_comp (Equiv.neg (DyadicTorus k)) fun z => (χ z).im * G z]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Equiv.neg_apply, hi, show G (-z) = G z from pair_neg _ _ _ _ _ z, neg_mul]
    linarith
  rw [hv, finiteTorusFourierCoeff, ← Complex.ofReal_natCast]
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => mul_comm _ _)
  · rw [Complex.ofReal_im, Complex.im_ofReal_mul, Complex.im_sum]
    simp only [Complex.im_ofReal_mul]
    rw [Finset.sum_congr rfl fun z _ => mul_comm _ _]
    exact (mul_eq_zero_of_right _ him).symm

theorem coefficient_le (hβ : 0 ≤ β) (ha : a ≠ e) (hh : 0 < h) (χ : Frequency k) :
    ‖finiteTorusFourierCoeff (pair β (dyadicProjection k) e a h) χ‖ ≤
      level β (dyadicProjection k) e h / h := by
  rw [← sum_pair β (dyadicProjection k) ha hh]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (pair_nonneg β _ hβ ha hh x)]

theorem coefficient_le_inverse (hβ : 0 < β) (χ : Frequency k) (hχ : χ ≠ 0) :
    ‖finiteTorusFourierCoeff (pair β (dyadicProjection k) e a h) χ‖ ≤
      β⁻¹ / isingTorusCharacterDispersion χ := by
  have hc : (0:ℝ) < Fintype.card (DyadicTorus k) := by exact_mod_cast Fintype.card_pos
  have hn : 0 ≤ mean (tilt β (dyadicProjection k) e h) (modeSquare a χ) := by
    rw [← integral_fieldLaw_eq_mean]
    exact integral_nonneg fun η => Complex.normSq_nonneg _
  have hm := congrArg norm (mean_mode (β := β) (e := e) (a := a) (h := h) χ)
  rw [Complex.norm_real, Real.norm_of_nonneg hn, norm_mul, Complex.norm_natCast] at hm
  have hb := mode_bound (e := e) (a := a) (h := h) hβ χ hχ
  rw [hm] at hb
  refine (mul_le_mul_iff_right₀ hc).mp (hb.trans_eq ?_)
  field_simp

/-- The transverse square sum in a homogeneous field. -/
theorem exists_pair_sum_sq_le (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) (e a : Fin N) (h : ℝ), a ≠ e → 0 < h →
      ∑ x, pair β (dyadicProjection k) e a h x ^ 2 ≤
        K * (Real.sqrt (level β (dyadicProjection k) e h / h) +
          (level β (dyadicProjection k) e h / h)^2 / Fintype.card (DyadicTorus k)) := by
  obtain ⟨K, hK, hb⟩ := exists_sum_sq_le β⁻¹ (inv_nonneg.mpr hβ.le)
  refine ⟨K, hK, fun k e a h ha hh => ?_⟩
  let X := level β (dyadicProjection k) e h / h
  have hn := pair_nonneg β (dyadicProjection k) hβ.le ha hh
  have h1 : ∑ x, pair β (dyadicProjection k) e a h x ^ 2 ≤ X := by
    rw [show X = _ from (sum_pair β (dyadicProjection k) ha hh).symm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [sq]
    exact mul_le_of_le_one_left (hn x) ((le_abs_self _).trans (abs_pair_le_one β _ x))
  have hX : 0 ≤ X := (Finset.sum_nonneg fun x _ => sq_nonneg _).trans h1
  rcases hX.eq_or_lt with h0 | hpos
  · refine (h1.trans_eq h0.symm).trans ?_
    positivity
  refine hb k _ X hpos h1 (fun χ => ?_) fun χ hχ => ?_
  · rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (coefficient_le hβ.le ha hh χ) 2
  · rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (coefficient_le_inverse hβ χ hχ) 2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
