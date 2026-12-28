module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Charge

/-!
# The flux around one of two spins

For the invariant three-point shape the flux through a small sphere
around the first spin tends to 4π times the two-spin function. It does
not depend on the radius, so this is the value for the central spin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress Stress.Insertion
open Critical.Interaction hiding radius
open Stress.Geometry Matrix
open OrderedPhase.Newton (Sphere sphere_area)
open Current.Insertion (radialPart turn)
open Stress.Insertion.Radial (Word)
open scoped Topology ContDiff

variable {K : Kernel 2} {J : VectorWord} {Δ q r : ℝ} {a b : Fin 2} {y : Point 2}

/-- The shape around the first spin at zero and the second spin at y. -/
def pairShape (Δ : ℝ) (y : Point 2) : Fin 3 → Point 2 → ℝ := fun i u =>
  (inversion (0 - u) i - inversion (y - u) i) /
    (radius (0 - y) ^ (2 * Δ - 1) * radius (0 - u) * radius (y - u))

private abbrev unitPoint (v : Sphere) : Point 2 := (v : OrderedPhase.Newton.Space).ofLp

private theorem unitPoint_radius (v : Sphere) : radius (unitPoint v) = 1 := by
  have h := radius_ray v one_pos
  simpa using h

/-- The regular angular density of the shape. -/
private def profile (Δ : ℝ) (y : Point 2) (s : ℝ) (v : Sphere) : ℝ :=
  (1 + s * (unitPoint v ⬝ᵥ inversion (y - s • unitPoint v))) /
    (radius y ^ (2 * Δ - 1) * radius (y - s • unitPoint v))

private theorem shape_flux (hr : 0 < r) (hy : r < radius y) :
    sphereFlux (pairShape Δ y) 0 r =
      ∫ v : Sphere, profile Δ y r v ∂(volume : Measure OrderedPhase.Newton.Space).toSphere := by
  rw [sphereFlux, OrderedPhase.Newton.angular, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (.of_forall fun v => ?_)
  let u : Point 2 := r • unitPoint v
  have hu : radius u = r := by rw [radius_smul hr.le, unitPoint_radius, mul_one]
  have hn : y - u ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hu] at hy
    exact hy.false
  have hp : (radius y ^ (2 * Δ - 1)) ≠ 0 := (Real.rpow_pos_of_pos (hr.trans hy) _).ne'
  have hd := (radius_pos hn).ne'
  have hs : radialPart (pairShape Δ y) 0 (r • (v : OrderedPhase.Newton.Space)) =
      (u ⬝ᵥ (inversion (0 - u) - inversion (y - u))) /
        (radius y ^ (2 * Δ - 1) * r * radius (y - u)) := by
    change (∑ i, u i * pairShape Δ y i (0 + u)) = _
    simp only [pairShape, zero_add, zero_sub, radius_neg, hu, dotProduct, Pi.sub_apply,
      Finset.sum_div, mul_div_assoc]
  have h₁ : u ⬝ᵥ inversion (0 - u) = -1 := by
    rw [zero_sub, inversion_neg, inversion, dotProduct_neg, dotProduct_smul, ← radius_sq, hu,
      smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  have h₂ : u ⬝ᵥ inversion (y - u) = r * (unitPoint v ⬝ᵥ inversion (y - u)) := by
    rw [smul_dotProduct, smul_eq_mul]
  dsimp only
  rw [hs, dotProduct_sub, h₁, h₂, profile]
  change -(r * ((-1 - r * (unitPoint v ⬝ᵥ inversion (y - u))) / _)) =
    (1 + r * (unitPoint v ⬝ᵥ inversion (y - u))) / (_ * radius (y - u))
  field_simp
  ring

private theorem profile_limit (hy : 1 < radius y) :
    Tendsto (fun s : ℝ => ∫ v : Sphere, profile Δ y s v
      ∂(volume : Measure OrderedPhase.Newton.Space).toSphere) (𝓝[>] 0)
      (𝓝 (4 * Real.pi * radius y ^ (-2 * Δ))) := by
  have hpos : 0 < radius y := one_pos.trans hy
  let κ : ℝ → ℝ := fun s => max 0 (min s (1 / 2))
  have hκ : Continuous κ := by fun_prop
  have hκ₀ (s : ℝ) : 0 ≤ κ s := le_max_left _ _
  have hκ₁ (s : ℝ) : κ s ≤ 1 / 2 := max_le (by norm_num) (min_le_right _ _)
  have hf : Continuous unitPoint := (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal
  have hz (z : ℝ × Sphere) : y - κ z.1 • unitPoint z.2 ≠ 0 := by
    intro h
    have hr : radius y = κ z.1 := by
      rw [sub_eq_zero.mp h, radius_smul (hκ₀ _), unitPoint_radius, mul_one]
    linarith [hκ₁ z.1]
  have hd : Continuous fun z : ℝ × Sphere => y - κ z.1 • unitPoint z.2 :=
    continuous_const.sub ((hκ.comp continuous_fst).smul (hf.comp continuous_snd))
  have hinv : Continuous fun z : ℝ × Sphere => inversion (y - κ z.1 • unitPoint z.2) :=
    continuous_iff_continuousAt.mpr fun z =>
      (Radial.inv_continuousAt (hz z)).comp (f := fun z : ℝ × Sphere => y - κ z.1 • unitPoint z.2)
        hd.continuousAt
  have hc : Continuous fun z : ℝ × Sphere => profile Δ y (κ z.1) z.2 := by
    refine (continuous_const.add ((hκ.comp continuous_fst).mul ?_)).div
      (continuous_const.mul (continuous_radius.comp hd)) fun z => ?_
    · exact (hf.comp continuous_snd).dotProduct hinv
    · exact mul_ne_zero (Real.rpow_pos_of_pos hpos _).ne' (radius_pos (hz z)).ne'
  have hI : Continuous fun s : ℝ => ∫ v : Sphere, profile Δ y (κ s) v
      ∂(volume : Measure OrderedPhase.Newton.Space).toSphere := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure OrderedPhase.Newton.Space).toSphere) hc isCompact_univ
  have h₀ : (∫ v : Sphere, profile Δ y (κ 0) v
      ∂(volume : Measure OrderedPhase.Newton.Space).toSphere) =
        4 * Real.pi * radius y ^ (-2 * Δ) := by
    have hp : ((radius y) ^ (2 * Δ - 1) * radius y)⁻¹ = radius y ^ (-2 * Δ) := by
      rw [← Real.rpow_add_one hpos.ne', ← Real.rpow_neg hpos.le]
      congr 1
      ring
    have he (v : Sphere) : profile Δ y (κ 0) v = radius y ^ (-2 * Δ) := by
      have hk : κ 0 = 0 := by simp [κ]
      rw [profile, hk, zero_mul, zero_smul, sub_zero, add_zero, one_div, hp]
    simp only [he, integral_const, sphere_area, smul_eq_mul]
  have ht := (hI.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h₀] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs hs'
  have hk : κ s = s := by
    simp only [κ]
    rw [min_eq_left hs'.le, max_eq_right (show 0 ≤ s from le_of_lt hs)]
  rw [hk]

/-- One spin at the center and one outside, for every coefficient. -/
theorem reading_pair (hJ : IsVectorInsertion K Δ J) (hq : HasPairCharge J Δ q)
    (hU : UnitTwoPoint K Δ) (a : Fin 2) (w : Word) (hw : w.length = 1) :
    chargeReading J Δ a w = q * turn a * spinReading K Δ (Current.Insertion.flip a) w := by
  obtain ⟨n, l, p, hd, hn, hi⟩ := w
  subst hw
  let w : Word := ⟨1, l, p, hd, hn, hi⟩
  let y := w.outer 0
  let b := l 0
  have hy : 1 < radius y := w.outside 0
  have hy₀ : (0 : Point 2) ≠ y := by
    intro h
    rw [← h] at hy
    norm_num [radius] at hy
  have hx : center w = ![0, y] := by
    funext k
    fin_cases k <;> rfl
  have hl (c : Fin 2) : (Fin.cons c l : Fin 2 → Fin 2) = ![c, b] := by
    funext k
    fin_cases k <;> rfl
  let κ := q * (-(orientation a b) / (4 * Real.pi))
  have hs (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      sphereFlux (wordCurrent J a w) 0 r = κ * sphereFlux (pairShape Δ y) 0 r := by
    have h := sphereFlux_similar (J := pairShape Δ y) (J' := wordCurrent J a w) (c' := 0)
      (c := 0) (κ := κ) hr one_pos fun i u hu => ?_
    · simpa using h
    · have hu₀ : u ≠ 0 := by
        rintro rfl
        rw [show radius (0 : Point 2) = 0 by simp [radius]] at hu
        exact hr.ne hu
      have huy : u ≠ y := by
        rintro rfl
        linarith
      rw [zero_add, one_smul, zero_add]
      change J 2 (Fin.cons a l) i u (center w) = _
      rw [hx, hl, hq a b u 0 y hu₀ huy hy₀ i, pairShape]
      simp only [κ]
      ring
  have hconst (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : sphereFlux (wordCurrent J a w) 0 (1 / 2) =
      κ * sphereFlux (pairShape Δ y) 0 r := by
    rw [← hs r hr hr']
    exact (conserved_word hJ (center_injective w) (Fin.cons a w.label)).radius_free
      (center_injective w) (center_avoids w (by norm_num) (by norm_num)) (center_avoids w hr hr')
      fun k => (center_inside w (by norm_num) (by norm_num) k).trans
        (center_inside w hr hr' k).symm
  have hflux : sphereFlux (wordCurrent J a w) 0 (1 / 2) =
      κ * (4 * Real.pi * radius y ^ (-2 * Δ)) := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      ((profile_limit (Δ := Δ) hy).const_mul κ)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds one_pos)] with r hr hr'
    rw [hconst r hr hr'.le, shape_flux hr (hr'.trans hy)]
  have hK (c : Fin 2) : K 2 ![c, b] ![0, y] = if c = b then radius y ^ (-2 * Δ) else 0 := by
    rw [hU c b 0 y hy₀]
    change (if c = b then radius (0 - y) ^ (-2 * Δ) else 0) = _
    rw [zero_sub, radius_neg]
  change (w.scale Δ)⁻¹ * _ = q * turn a * ((w.scale Δ)⁻¹ * K 2 (Fin.cons _ l) (center w))
  have hval : K 2 (Fin.cons (Current.Insertion.flip a) l) (center w) =
      if Current.Insertion.flip a = b then radius y ^ (-2 * Δ) else 0 :=
    (congrArg₂ (fun (l' : Fin 2 → Fin 2) (x : Config 2 2) => K 2 l' x) (hl _) hx).trans (hK _)
  refine Eq.trans ?_ (congrArg (fun t => q * turn a * ((w.scale Δ)⁻¹ * t)) hval.symm)
  rw [hflux]
  have hπ := Real.pi_ne_zero
  simp only [κ]
  generalize b = b
  fin_cases a <;> fin_cases b <;>
    simp [orientation, turn, Current.Insertion.flip] <;> field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
