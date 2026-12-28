module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Angle

/-!
# From smooth angles to the flux through a sphere

The field is continuous away from finitely many points and pairs with
the gradient of every angle that is constant near these points. A
radial cutoff keeps the field near the sphere, where the caps read the
flux.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter Set
open Insertion (capSlope slope cap slope_cap)
open Lattice.Contact (gradient gradient_apply)
open Stress.Geometry (continuous_radius)
open scoped Topology ContDiff

variable {n : ℕ} {J : Fin 3 → Point 2 → ℝ} {y : Config 2 n} {w : Fin n → ℝ} {c : Point 2}
  {p q r δ : ℝ}

theorem radius_nonneg (x : Point 2) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem cap_contDiff {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (c : Point 2) :
    ContDiff ℝ ∞ fun x : Point 2 => cap θ (x - c) := by
  have h : (fun x : Point 2 => cap θ (x - c)) = θ ∘ fun x : Point 2 => ∑ i, (x i - c i) ^ 2 := by
    funext x
    change θ (Real.sqrt (∑ i, (x i - c i) ^ 2) ^ 2) = _
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    rfl
  rw [h]
  exact hθ.comp (ContDiff.sum fun i _ => ((contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := Point 2)) i).sub contDiff_const).pow 2)

/-- The cap as a real test. -/
def capTest (p q : ℝ) (h : p < q) (c : Point 2) : RealTest :=
  HasCompactSupport.toSchwartzMap (f := fun x : Point 2 => cap (profile p q) (x - c))
    ((Insertion.cap_compact (T := q) fun _ ht => profile_zero h ht).comp_homeomorph
      (Homeomorph.subRight c)) (cap_contDiff (profile_smooth p q) c)

theorem capTest_apply (h : p < q) (c x : Point 2) :
    capTest p q h c x = profile p q (radius (x - c) ^ 2) := rfl

theorem capTest_compact (h : p < q) (c : Point 2) : HasCompactSupport ⇑(capTest p q h c) :=
  (Insertion.cap_compact (T := q) fun _ ht => profile_zero h ht).comp_homeomorph
    (Homeomorph.subRight c)

theorem capTest_gradient (h : p < q) (c x : Point 2) (i : Fin 3) :
    gradient (capTest p q h c) i x = capSlope (profile p q) i (x - c) := by
  have hd := congrFun (slope_cap ((profile_smooth p q).of_le (by exact_mod_cast le_top)) i)
    (x - c)
  rw [gradient_apply, ← hd]
  change _ = fderiv ℝ (cap (profile p q)) (x - c) (Pi.single i 1)
  rw [← fderiv_comp_sub]
  rfl

/-- The field pairs with every angle that is constant near the marked points. -/
def HasAngles (J : Fin 3 → Point 2 → ℝ) (y : Config 2 n) (w : Fin n → ℝ) : Prop :=
  ∀ ξ : RealTest, HasCompactSupport ⇑ξ → (∀ k, ∃ a : ℝ, ∀ᶠ x in 𝓝 (y k), ξ x = a) →
    ∫ x, ∑ i, gradient ξ i x * J i x = ∑ k, ξ (y k) * w k

/-- One on a shell around radius r and zero away from the radii r − δ and r + δ. -/
def shell (r δ : ℝ) (c x : Point 2) : ℝ :=
  (1 - profile ((r - δ) ^ 2) ((r - δ / 2) ^ 2) (radius (x - c) ^ 2)) *
    profile ((r + δ / 2) ^ 2) ((r + δ) ^ 2) (radius (x - c) ^ 2)

theorem shell_continuous (r δ : ℝ) (c : Point 2) : Continuous (shell r δ c) := by
  have hr : Continuous fun x : Point 2 => radius (x - c) ^ 2 :=
    (continuous_radius.comp (continuous_id.sub continuous_const)).pow 2
  exact (continuous_const.sub ((profile_smooth _ _).continuous.comp hr)).mul
    ((profile_smooth _ _).continuous.comp hr)

private theorem inner_lt (hδ : 0 < δ) (hr : δ < r) : (r - δ) ^ 2 < (r - δ / 2) ^ 2 :=
  pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

private theorem outer_lt (hδ : 0 < δ) (hr : δ < r) : (r + δ / 2) ^ 2 < (r + δ) ^ 2 :=
  pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

theorem shell_one (hδ : 0 < δ) (hr : δ < r) {x : Point 2}
    (h₁ : (r - δ / 2) ^ 2 ≤ radius (x - c) ^ 2) (h₂ : radius (x - c) ^ 2 ≤ (r + δ / 2) ^ 2) :
    shell r δ c x = 1 := by
  rw [shell, profile_zero (inner_lt hδ hr) h₁, profile_one (outer_lt hδ hr) h₂, sub_zero, one_mul]

theorem shell_zero (hδ : 0 < δ) (hr : δ < r) {x : Point 2} (h : δ < |radius (x - c) - r|) :
    shell r δ c x = 0 := by
  have h₀ := radius_nonneg (x - c)
  rcases lt_abs.mp h with h | h
  · rw [shell, profile_zero (outer_lt hδ hr) (pow_le_pow_left₀ (by linarith) (by linarith) 2),
      mul_zero]
  · rw [shell, profile_one (inner_lt hδ hr) (pow_le_pow_left₀ h₀ (by linarith) 2), sub_self,
      zero_mul]

theorem far_eventually {x : Point 2} (h : δ < |radius (x - c) - r|) :
    ∀ᶠ u in 𝓝 x, δ < |radius (u - c) - r| :=
  (isOpen_lt continuous_const ((continuous_radius.comp
    (continuous_id.sub continuous_const)).sub continuous_const).abs).mem_nhds h

theorem cut_continuous (hJ : ∀ i, ContinuousOn (J i) {x | ∀ k, x ≠ y k}) (hδ : 0 < δ)
    (hr : δ < r) (hy : ∀ k, δ < |radius (y k - c) - r|) (i : Fin 3) :
    Continuous fun x => shell r δ c x * J i x := by
  have ho : IsOpen {x : Point 2 | ∀ k, x ≠ y k} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_ne
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : ∀ k, x ≠ y k
  · exact (shell_continuous r δ c).continuousAt.mul ((hJ i).continuousAt (ho.mem_nhds hx))
  · push Not at hx
    obtain ⟨k, rfl⟩ := hx
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [far_eventually (hy k)] with u hu
    rw [shell_zero hδ hr hu, zero_mul]

theorem cap_locked (h : p < q) (hδ : 0 < δ) (hr : δ < r) (h₁ : (r - δ / 2) ^ 2 ≤ p)
    (h₂ : q ≤ (r + δ / 2) ^ 2) {x : Point 2} (hx : δ < |radius (x - c) - r|) :
    capTest p q h c x = if radius (x - c) < r then 1 else 0 := by
  have h₀ := radius_nonneg (x - c)
  rw [capTest_apply]
  rcases lt_abs.mp hx with hx | hx
  · rw [ite_eq_right (by linarith), profile_zero h
      (h₂.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2))]
  · rw [ite_eq_left (by linarith), profile_one h
      ((pow_le_pow_left₀ h₀ (by linarith) 2).trans h₁)]

theorem cut_caps (hW : HasAngles J y w) (hδ : 0 < δ) (hr : δ < r)
    (hy : ∀ k, δ < |radius (y k - c) - r|) :
    HasCaps (fun i x => shell r δ c x * J i x) c r (δ / 2)
      (∑ k, if radius (y k - c) < r then w k else 0) := by
  intro p q h₁ h h₂
  have hc := hW (capTest p q h c) (capTest_compact h c) fun k =>
    ⟨if radius (y k - c) < r then 1 else 0, by
      have hs : ∀ᶠ u in 𝓝 (y k), (radius (u - c) < r ↔ radius (y k - c) < r) := by
        have ho := continuous_radius.comp (continuous_id.sub (continuous_const (y := c)))
        rcases lt_or_ge (radius (y k - c)) r with hk | hk
        · filter_upwards [(isOpen_lt ho continuous_const).mem_nhds hk] with u hu
          exact iff_of_true hu hk
        · have hk' : r < radius (y k - c) := by
            rcases hk.lt_or_eq with hk | hk
            · exact hk
            · have := hy k
              rw [← hk, sub_self, abs_zero] at this
              exact (this.not_gt hδ).elim
          filter_upwards [(isOpen_lt continuous_const ho).mem_nhds hk'] with u hu
          exact iff_of_false (not_lt.mpr (le_of_lt hu)) (not_lt.mpr hk)
      filter_upwards [far_eventually (hy k), hs] with u hu hs
      rw [cap_locked h hδ hr h₁ h₂ hu]
      simp only [hs]⟩
  have hl : (∫ x, ∑ i, capSlope (profile p q) i (x - c) * (shell r δ c x * J i x)) =
      ∫ x, ∑ i, gradient (capTest p q h c) i x * J i x := by
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ => ?_)
    rw [capTest_gradient]
    by_cases hz : deriv (profile p q) (radius (x - c) ^ 2) = 0
    · rw [capSlope, hz, zero_mul, zero_mul, zero_mul]
    · have h₃ := not_lt.mp fun h0 => hz (profile_deriv_zero h (.inl h0))
      have h₄ := not_lt.mp fun h0 => hz (profile_deriv_zero h (.inr h0))
      rw [shell_one hδ hr (h₁.trans h₃) (h₄.trans h₂), one_mul]
  rw [hl, hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cap_locked h hδ hr h₁ h₂ (hy k), ite_mul, one_mul, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
