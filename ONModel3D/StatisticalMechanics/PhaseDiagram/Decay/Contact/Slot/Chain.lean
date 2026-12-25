module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Convert

/-! The open paths over the amplitudes are the chains over the squared radii which are
left, for every source which vanishes with every amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory Function
open FixedCenter.Large.Wick
open QuantumFieldTheory.SpinField.NonGaussian
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
  (Inside Good carry rest rest_eq rest_add rest_smul solve trace)
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {J : V → V → ℝ} {f : V → ℝ}
  {G : (V → ℝ) → ℝ} {B : ℝ}

/-- The amplitudes of a table of squared radii. -/
def roots (q : V → ℝ) : V → ℝ := fun x => √(q x)

omit [Fintype V] [DecidableEq V] in
theorem continuous_roots : Continuous (roots (V := V)) :=
  continuous_pi fun x => (continuous_apply x).sqrt

omit [Fintype V] in
theorem roots_update (q : V → ℝ) (a : V) (t : ℝ) :
    roots (update q a t) = update (roots q) a √t := by
  funext x
  rcases eq_or_ne x a with rfl | hx
  · simp [roots]
  · simp [roots, update_of_ne hx]

omit [Fintype V] [DecidableEq V] in
theorem roots_le {q : V → ℝ} (hq : Inside q) (x : V) : |roots q x| ≤ 1 := by
  rw [roots, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (hq.2 x)

/-- One stay of the time as one stay of the amplitude. -/
theorem stay_change {Ψ : (V → ℝ) → ℝ} (q : V → ℝ) (a : V) (hq : 0 ≤ q a) :
    ∫ t in Set.Ioo 0 (q a), Ψ (roots (update q a t)) / (2 * ∏ x, roots (update q a t) x) =
      sweep a Ψ (roots q) / ∏ x, roots q x := by
  set p := ∏ x ∈ Finset.univ.erase a, roots q x with hp
  have hprod (t : ℝ) : ∏ x, roots (update q a t) x = p * √t := by
    rw [roots_update]
    exact prod_update (fun s => s) (roots q) a √t
  have hprod' : ∏ x, roots q x = p * √(q a) := by
    have := hprod (q a)
    rwa [update_eq_self] at this
  have himg : (fun t : ℝ => t ^ 2) '' Set.Ioo 0 √(q a) = Set.Ioo 0 (q a) := by
    ext s
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨by positivity, (Real.lt_sqrt h0.le).mp h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨√s, ⟨Real.sqrt_pos.mpr h0, Real.sqrt_lt_sqrt h0.le h1⟩, Real.sq_sqrt h0.le⟩
  have hinj : Set.InjOn (fun t : ℝ => t ^ 2) (Set.Ioo 0 √(q a)) := fun s hs t ht h =>
    (pow_left_inj₀ hs.1.le ht.1.le two_ne_zero).mp h
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_pow 2 t).hasDerivWithinAt) hinj]
  have h1 : ∫ t in Set.Ioo 0 √(q a), |(2 : ℕ) * t ^ (2 - 1)| •
      (Ψ (roots (update q a (t ^ 2))) / (2 * ∏ x, roots (update q a (t ^ 2)) x)) =
        ∫ t in Set.Ioo 0 √(q a), Ψ (update (roots q) a t) / p := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    rw [hprod, roots_update, Real.sqrt_sq ht0.le, smul_eq_mul, abs_of_pos (by positivity)]
    rcases eq_or_ne p 0 with h0 | h0
    · simp [h0]
    · push_cast
      field_simp
  rw [h1, integral_div, sweep, show roots q a = √(q a) from rfl,
    intervalIntegral.integral_of_le (Real.sqrt_nonneg _), integral_Ioc_eq_integral_Ioo, hprod']
  rcases hq.eq_or_lt with h0 | h0
  · simp [← h0]
  · have : √(q a) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    rw [mul_comm p, mul_div_mul_left _ _ this]

/-- The chains from the first-step equation. -/
theorem path_chain (g : Bridge.Graph V E) (hJg : ∀ a c, J a c = 2 * g.jump a c)
    (hJ0 : ∀ x y, 0 ≤ J x y) (hG : Continuous G) (hB : 0 ≤ B)
    (hGB : ∀ r : V → ℝ, (∀ x, |r x| ≤ 1) → |G r| ≤ B * ∏ x, |r x|) (a : V) :
    path J (fun z r => f z * G r) a 1 =
      ∑ b, ∫ q, f b * (G (roots q) / (2 * ∏ x, roots q x)) ∂trace g a b 1 := by
  have hc (z : V) : Continuous fun r : V → ℝ => f z * G r := continuous_const.mul hG
  have hW := continuous_path (J := J) hc
  let S : ℝ := ∑ z, |f z|
  have hS : 0 ≤ S := Finset.sum_nonneg fun z _ => abs_nonneg _
  have hfS (z : V) : |f z| ≤ S := Finset.single_le_sum (f := fun z => |f z|)
    (fun z _ => abs_nonneg _) (Finset.mem_univ z)
  obtain ⟨C, hC, hCW⟩ := exists_path_prod (g := fun z r => f z * G r) hJ0
    (mul_nonneg hS hB) fun z r hr => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hfS z) (hGB r hr) (abs_nonneg _) hS
  let pr (q : V → ℝ) : ℝ := ∏ x, roots q x
  have hpr : Continuous pr := continuous_finsetProd _ fun x _ =>
    (continuous_apply x).comp continuous_roots
  have hpr0 (q : V → ℝ) : 0 ≤ pr q := Finset.prod_nonneg fun x _ => Real.sqrt_nonneg _
  have habs (q : V → ℝ) : ∏ x, |roots q x| = pr q :=
    Finset.prod_congr rfl fun x _ => abs_of_nonneg (Real.sqrt_nonneg _)
  -- functions which are bounded by the product are bounded after the division
  have good {F : (V → ℝ) → ℝ} (hF : Continuous F) {D : ℝ} (hD : 0 ≤ D)
      (hFD : ∀ r : V → ℝ, (∀ x, |r x| ≤ 1) → |F r| ≤ D * ∏ x, |r x|) :
      Good fun q => ((F (roots q) / pr q : ℝ) : ℂ) := by
    refine ⟨Complex.measurable_ofReal.comp
      ((hF.comp continuous_roots).measurable.div hpr.measurable), D, fun q hq => ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (hpr0 q)]
    refine div_le_of_le_mul₀ (hpr0 q) hD ?_
    rw [← habs]
    exact hFD _ (roots_le hq)
  let U (z : V) (q : V → ℝ) : ℂ := ((path J (fun z r => f z * G r) z (roots q) / pr q : ℝ) : ℂ)
  let T (z : V) (q : V → ℝ) : ℂ := ((f z * (G (roots q) / (2 * pr q)) : ℝ) : ℂ)
  have hU (z : V) : Good (U z) := good (hW z) hC (hCW z)
  have hT (z : V) : Good (T z) := by
    have h1 := (good hG hB hGB).smul ((f z / 2 : ℝ) : ℂ)
    convert h1 using 2 with q
    simp only [T]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_comm 2 (pr q), ← div_div]
    ring
  have heq (z : V) (q : V → ℝ) (hq : Inside q) :
      U z q = rest z (T z) q + ∑ c, (g.jump z c : ℂ) * rest z (U c) q := by
    let Ψ (r : V → ℝ) : ℝ := f z * G r + ∑ c, J z c * path J (fun z r => f z * G r) c r
    have hsum : Good fun q => ∑ c, (g.jump z c : ℂ) * U c q :=
      Good.sum _ fun c => (hU c).smul _
    have h1 : rest z (fun q => ∑ c, (g.jump z c : ℂ) * U c q) q =
        ∑ c, (g.jump z c : ℂ) * rest z (U c) q := by
      rw [show rest z (fun q => ∑ c, (g.jump z c : ℂ) * U c q) q =
        ∑ c, rest z (fun q => (g.jump z c : ℂ) * U c q) q from
          Path.carry_sum _ _ z z (fun c => (hU c).smul _) q]
      exact Finset.sum_congr rfl fun c _ => rest_smul z _ _ q
    rw [← h1, ← rest_add z (hT z) hsum, rest_eq z hq ((hT z).add hsum)]
    have h2 (q : V → ℝ) : T z q + ∑ c, (g.jump z c : ℂ) * U c q =
        ((Ψ (roots q) / (2 * pr q) : ℝ) : ℂ) := by
      simp only [T, U]
      push_cast
      simp only [Ψ, hJg]
      push_cast
      rw [add_div, Finset.sum_div]
      refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun c _ => ?_)
      rcases eq_or_ne ((pr q : ℝ) : ℂ) 0 with h0 | h0
      · simp [h0]
      · field_simp
    simp only [h2]
    rw [integral_complex_ofReal, stay_change (Ψ := Ψ) q z (hq.1 z)]
    simp only [U]
    rw [show path J (fun z r => f z * G r) z = sweep z Ψ from path_eq hc z]
  have h1 : Inside (1 : V → ℝ) := ⟨fun _ => zero_le_one, le_rfl⟩
  have hsol := solve g hU hT heq a h1
  have hr1 : roots (1 : V → ℝ) = 1 := by funext x; simp [roots]
  have hU1 : U a 1 = ((path J (fun z r => f z * G r) a 1 : ℝ) : ℂ) := by
    simp only [U, pr, hr1]
    simp
  rw [hU1] at hsol
  apply Complex.ofReal_injective
  rw [hsol, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Path.carry, ← integral_complex_ofReal]

/-- The open paths of the window as chains. -/
theorem opens_chain (g : Bridge.Graph V E) (hJg : ∀ a c, J a c = 2 * g.jump a c)
    (hJ0 : ∀ x y, 0 ≤ J x y) (hG : Continuous G) (hB : 0 ≤ B)
    (hGB : ∀ r : V → ℝ, (∀ x, |r x| ≤ 1) → |G r| ≤ B * ∏ x, |r x|) :
    2 * opens J f G 1 = ∑ a, ∑ b, f a * f b *
      ∫ q, G (roots q) / ∏ x, roots q x ∂trace g a b 1 := by
  rw [opens, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [path_chain g hJg hJ0 hG hB hGB a, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, show (fun q : V → ℝ => G (roots q) / (2 * ∏ x, roots q x)) =
    fun q => (1 / 2) * (G (roots q) / ∏ x, roots q x) from funext fun q => by
      rw [mul_comm 2, ← div_div]; ring, integral_const_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
