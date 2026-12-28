module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Line

/-!
# Moving one magnetic point in a complex direction

Place the center slightly behind the chosen point. The motion along the
axis is then radial, and one spin has an explicit Gram kernel. The cost
is a fixed power of the inverse spacing, for configurations of any size.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- One spin on the ray of a unit vector. -/
def ray_state (K : Kernel 2) (Δ : ℝ) (c : Fin 2) (e : Point 2) (x : ℝ) :
    Space (magneticExtension K) Δ :=
  state (magneticExtension K) Δ (fun _ : Fin 1 => c) (fun _ => x • e)

theorem ray_good {e : Point 2} (he : radius e = 1) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    Good (fun _ : Fin 1 => x • e) := by
  have hr : radius (x • e) = x := by rw [radius_smul hx.1.le, he, mul_one]
  refine ⟨Function.injective_of_subsingleton _, fun _ h₀ => ?_, fun _ => by rw [hr]; exact hx.2⟩
  have h₁ : x • e = 0 := h₀
  rw [h₁] at hr
  simp [radius] at hr
  exact hx.1.ne hr

theorem ray_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (c : Fin 2) {e : Point 2}
    (he : radius e = 1) {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    ⟪ray_state K Δ c e x, ray_state K Δ c e y⟫ = 1 / (1 - x * y) ^ (2 * Δ) := by
  have hc := magneticExtension_conformal hν hS h
  have hxy : 0 < 1 - x * y := sub_pos.mpr ((mul_lt_of_lt_one_left hy.1 hx.2).trans hy.2)
  have hsub : x⁻¹ - y = x⁻¹ * (1 - x * y) := by
    have := hx.1.ne'
    field_simp
  have hpos : 0 < x⁻¹ - y := by rw [hsub]; exact mul_pos (inv_pos.mpr hx.1) hxy
  have hi : inversion (x • e) = x⁻¹ • e := by
    rw [inv_scale hx.1, inversion, he]
    simp
  have hr : radius (x⁻¹ • e - y • e) = x⁻¹ - y := by
    rw [← sub_smul, radius_smul hpos.le, he, mul_one]
  have hne : x⁻¹ • e ≠ y • e := by
    intro h₀
    rw [h₀, sub_self] at hr
    simp [radius] at hr
    exact hpos.ne hr
  have hp : Fin.append (inversion ∘ fun _ : Fin 1 => x • e) (fun _ : Fin 1 => y • e) =
      ![x⁻¹ • e, y • e] := by
    funext i
    fin_cases i
    · exact hi
    · rfl
  have hl : Fin.append (fun _ : Fin 1 => c) (fun _ : Fin 1 => c) = ![c, c] := by
    funext i
    fin_cases i <;> rfl
  have hs : ((ray_good he hx).word fun _ => c).scale Δ = x ^ (2 * Δ) := by
    change (∏ _i : Fin 1, radius (x • e) ^ (2 * Δ)) = _
    rw [Fin.prod_univ_one, radius_smul hx.1.le, he, mul_one]
  have hk : spin (magneticExtension K) (1+1)
      (Fin.append (fun _ : Fin 1 => c) (fun _ : Fin 1 => c))
      (Fin.append (inversion ∘ fun _ : Fin 1 => x • e) (fun _ : Fin 1 => y • e)) =
      (x⁻¹ - y) ^ (-2 * Δ) := by
    rw [spin_magnetic]
    refine (congrArg₂ (fun (a : Fin 2 → Fin 2) (b : Config 2 2) => K 2 a b) hl hp).trans ?_
    have hn := (h.normalization c c _ _ hne).trans (ite_eq_left rfl)
    rw [interaction_radius, hr] at hn
    exact hn
  rw [ray_state, ray_state, inner_state hc _ (ray_good he hx) _ (ray_good he hy), pairing, hs]
  refine (congrArg ((x ^ (2 * Δ))⁻¹ * ·) hk).trans ?_
  rw [hsub, Real.mul_rpow (inv_nonneg.mpr hx.1.le) hxy.le, Real.inv_rpow hx.1.le,
    show -2 * Δ = -(2 * Δ) by ring, Real.rpow_neg hx.1.le, inv_inv, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hx.1 _).ne', one_mul, Real.rpow_neg hxy.le, one_div]

/-- One point moves along a unit direction over a disk of radius δ/16. -/
theorem point_section (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (κ : Type) [Fintype κ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (c : Fin 2) (l : κ → Fin 2)
      (y : κ → Point 2) (p e : Point 2), radius e = 1 →
      (∀ i j, i ≠ j → δ ≤ radius (y i - y j)) → (∀ i, δ ≤ radius (y i - p)) →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 (δ/16)) ∧
        (∀ w ∈ ball 0 (δ/16), ‖F w‖ ≤ C * (δ⁻¹) ^ (2 * Fintype.card κ + 1)) ∧
        ∀ t : ℝ, |t| < δ/16 → F t =
          (word K (Sum.elim (fun _ : Fin 1 => c) l)
            (Sum.elim (fun _ : Fin 1 => p + t • e) y) : ℂ) := by
  have hΔ : 0 < Δ := one_half_pos.trans h.lower
  obtain ⟨C₀, hC₀, hray⟩ := ray (by positivity : 0 < 2 * Δ) (by norm_num : (0:ℝ) < 3/4)
    (by norm_num)
  let n := Fintype.card κ
  have hcount : 0 ≤ Wick.count n := by unfold Wick.count; positivity
  refine ⟨4 * C₀ * (Wick.count n * ((((n:ℝ) + 2) * 4) ^ n)), by positivity, ?_⟩
  intro δ hδ h₁ c l y p e he hy hp
  let q := 4 / δ
  have hq : 0 < q := by positivity
  let o := p - (δ/8) • e
  have hro : radius ((δ/8) • e) = δ/8 := by rw [radius_smul (by positivity), he, mul_one]
  have ho (i) : 7 * δ / 8 ≤ radius (y i - o) := by
    have hs := Fixed.Shell.Plane.radius_sub (y i - p) (-((δ/8) • e))
    rw [radius_neg, hro, show y i - p - -((δ/8) • e) = y i - o by simp only [o]; abel] at hs
    linarith [hp i]
  have hd (i) : 2 ≤ q * radius (y i - o) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ho i) hq.le)
    simp only [q]
    field_simp
    norm_num
  have hyi : Function.Injective y := by
    intro i j hij
    by_contra hne
    have := hy i j hne
    rw [hij, sub_self] at this
    simp [radius] at this
    linarith
  have hd' (i) : 1 < radius (q • (y i - o)) := by
    rw [radius_smul hq.le]
    linarith [hd i]
  let v := outer K Δ l (fun i => q • (y i - o))
  obtain ⟨F, hF, hb, ht⟩ := hray (ray_state K Δ c e)
    (fun x hx y hy => ray_inner hν hS h c he hx hy) v
  let g := fun w : ℂ => 1/2 + (q:ℂ) * w
  have hm : Set.MapsTo g (ball 0 (δ/16)) (ball 0 (3/4)) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    have hw' : ‖(q:ℂ) * w‖ < 1/4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
      refine (mul_lt_mul_of_pos_left hw hq).trans_eq ?_
      simp only [q]
      field_simp
      norm_num
    refine (norm_add_le _ _).trans_lt ?_
    norm_num at hw' ⊢
    linarith
  have hn := outer_norm hν hS h hq o l (half_pos hδ) (by linarith)
    (fun i j hij => (half_le_self hδ.le).trans (hy i j hij))
    (fun i => by linarith [ho i]) hd
  let A := q ^ (((1:ℕ):ℝ) * Δ + n * Δ)
  have hA : 0 ≤ A := Real.rpow_nonneg hq.le _
  have hAv : A * ‖v‖ ≤ 4 * δ⁻¹ * (Wick.count n * ((((n:ℝ) + 2) * 4) ^ n * (δ⁻¹) ^ (2*n))) := by
    have hq' : q ^ (((1:ℕ):ℝ) * Δ) ≤ 4 * δ⁻¹ := by
      have hq₁ : 1 ≤ q := by
        rw [one_le_div hδ]
        linarith
      rw [Nat.cast_one, one_mul, ← div_eq_mul_inv]
      exact (Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith [h.upper] : Δ ≤ 1)).trans_eq
        (Real.rpow_one q)
    simp only [A]
    rw [Real.rpow_add hq, mul_assoc]
    refine mul_le_mul hq' (hn.trans_eq ?_) (by positivity) (by positivity)
    have h₄ : ((Fintype.card κ : ℝ) + 2) * ((δ/2)⁻¹) ^ 2 = (((n:ℝ) + 2) * 4) * (δ⁻¹) ^ 2 := by
      rw [inv_div, div_eq_mul_inv]
      simp only [n]
      ring
    rw [h₄, mul_pow, ← pow_mul]
  refine ⟨fun w => (A:ℂ) * F (g w), (hF.comp (by fun_prop) hm).const_mul _, fun w hw => ?_,
    fun t ht' => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left (hb _ (hm hw)) hA).trans ?_
    calc
      _ = C₀ * (A * ‖v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAv hC₀
      _ = _ := by rw [pow_succ]; ring
  · have hq₂ : q * (δ/16) = 1/4 := by simp only [q]; field_simp; norm_num
    have hqt : |q * t| < 1/4 := by
      rw [abs_mul, abs_of_pos hq, ← hq₂]
      exact mul_lt_mul_of_pos_left ht' hq
    have hqt' := abs_lt.mp hqt
    have hx : 1/2 + q * t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hpt : (fun _ : Fin 1 => q • (p + t • e - o)) = fun _ => (1/2 + q * t) • e := by
      funext _
      have h₂ : q * (δ/8) = 1/2 := by simp only [q]; field_simp; norm_num
      rw [show p + t • e - o = (δ/8 + t) • e by simp only [o]; module, smul_smul, mul_add, h₂]
    have hgood : Good fun i : Fin 1 => q • ((fun _ : Fin 1 => p + t • e) i - o) := by
      rw [hpt]
      exact ray_good he hx
    have hw := word_inner (magneticExtension_conformal hν hS h) h.primary hq o
      (fun _ : Fin 1 => c) l hgood hyi hd'
    have hgt : g (t:ℂ) = ((1/2 + q * t : ℝ) : ℂ) := by simp only [g]; push_cast; ring
    change (A:ℂ) * F (g t) = _
    rw [hgt, ht _ hx.1 (by linarith), hw, real_inner_comm, add_mul, Complex.ofReal_mul]
    congr 3
    exact congrArg (state (magneticExtension K) Δ (fun _ : Fin 1 => c)) hpt.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
