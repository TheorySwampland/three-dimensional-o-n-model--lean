module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window

/-!
# The radial norm of two distant windows

In units of a small length ρ the two points of a fixed pair are far away.
The exterior norm seen from the reference cube then has the power
2 + 2Δ of ρ, with a coefficient which tends to zero when the spin-one
square does. The estimate is uniform over compact sets of pairs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT Stress
open Critical.Interaction hiding radius
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Shear.Net.Pair (Far Supported relative)
open Stress.Shear.Positive (places inv_place)
open QFTInfra.Field.CorrelationFunction
open scoped Topology RealInnerProductSpace

variable {K : Kernel 2} {P : Four} {Δ ε : ℝ} {f g : RealTest}

/-- The center of the reference cube. -/
def cubeCenter : Point 2 := Pi.single 0 (-2)

/-- The inverted positions of a pair seen from the moving cube center. -/
def seen (ρ : ℝ) (y : Config 2 2) : Config 2 2 := fun i => inversion (y i - ρ • cubeCenter)

theorem relative_seen {ρ : ℝ} (hρ : 0 < ρ) {y : Config 2 2}
    (hy : ∀ i, y i - ρ • cubeCenter ≠ 0) (i : Fin 2) :
    inversion ((ρ⁻¹ • y) i - cubeCenter) = ρ • seen ρ y i := by
  have he : (ρ⁻¹ • y) i - cubeCenter = ρ⁻¹ • (y i - ρ • cubeCenter) := by
    rw [Pi.smul_apply, smul_sub, inv_smul_smul₀ hρ.ne']
  rw [he, inv_place _ (hy i) (inv_pos.mpr hρ), inv_inv]
  rfl

theorem visible_seen (K : Kernel 2) (Δ : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) {y : Config 2 2}
    (hy : ∀ i, y i - ρ • cubeCenter ≠ 0) :
    visible K Δ cubeCenter r (ρ⁻¹ • y) = ρ ^ (2 + 2 * Δ) *
      (size Δ (seen ρ y) * r ^ (2 * Δ) *
        (ρ ^ (2 * Δ - 2) * ‖wedge (magneticExtension K) Δ (ρ • (r • seen ρ y))‖)) := by
  have hp : places (relative cubeCenter (ρ⁻¹ • y)).1 (relative cubeCenter (ρ⁻¹ • y)).2 r =
      ρ • (r • seen ρ y) := by
    funext i
    fin_cases i
    · change r • inversion ((ρ⁻¹ • y) 0 - cubeCenter) = _
      rw [relative_seen hρ hy, smul_comm]
      rfl
    · change r • inversion ((ρ⁻¹ • y) 1 - cubeCenter) = _
      rw [relative_seen hρ hy, smul_comm]
      rfl
  have hr (i : Fin 2) : 0 ≤ radius (seen ρ y i) := Real.sqrt_nonneg _
  have hw : Shear.Net.Pair.weight Δ (relative cubeCenter (ρ⁻¹ • y)) =
      ρ ^ (4 * Δ) * size Δ (seen ρ y) := by
    change radius (inversion ((ρ⁻¹ • y) 0 - cubeCenter)) ^ (2 * Δ) *
      radius (inversion ((ρ⁻¹ • y) 1 - cubeCenter)) ^ (2 * Δ) = _
    rw [relative_seen hρ hy, relative_seen hρ hy, radius_smul hρ.le, radius_smul hρ.le,
      Real.mul_rpow hρ.le (hr _), Real.mul_rpow hρ.le (hr _), size, Fin.prod_univ_two,
      show 4 * Δ = 2 * Δ + 2 * Δ by ring, Real.rpow_add hρ]
    ring
  have he : ρ ^ (4 * Δ) = ρ ^ (2 + 2 * Δ) * ρ ^ (2 * Δ - 2) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  rw [visible, hp, hw, he]
  ring

theorem seen_limit {y : Config 2 2} (hy : ∀ i, y i ≠ 0) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    {Y : ℕ → Config 2 2} (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun k => seen (ρ k) (Y k)) atTop (𝓝 (inversion ∘ y)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h : Tendsto (fun k => Y k i - ρ k • cubeCenter) atTop (𝓝 (y i)) := by
    simpa using (tendsto_pi_nhds.mp hY i).sub (hρ.smul_const cubeCenter)
  exact (inv_continuousAt (hy i)).tendsto.comp h

private theorem shrink_good {w : Config 2 2} (hi : Function.Injective w) (hw : ∀ i, w i ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ m : ℝ, 0 < m ∧ Good (m⁻¹ • (r • w)) := by
  have h₁ := radius_pos (hw 0)
  have h₂ := radius_pos (hw 1)
  let m := r * (radius (w 0) + radius (w 1)) + 1
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m, hm, fun i j he => hi (smul_right_injective _ hr.ne' (smul_right_injective _
    (inv_pos.mpr hm).ne' he)), fun i => smul_ne_zero (inv_pos.mpr hm).ne'
      (smul_ne_zero hr.ne' (hw i)), fun i => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, radius_smul (inv_pos.mpr hm).le, radius_smul hr.le,
    inv_mul_lt_iff₀ hm, mul_one]
  have h₃ := mul_pos hr h₁
  have h₄ := mul_pos hr h₂
  have h₅ : m = r * radius (w 0) + r * radius (w 1) + 1 := by unfold m; ring
  rw [h₅]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

private theorem rescale {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (Δ : ℝ) (v : Config 2 2) :
    m ^ (2 - 2 * Δ) * ((ρ * m) ^ (2 * Δ - 2) *
      ‖wedge (magneticExtension K) Δ ((ρ * m) • (m⁻¹ • v))‖) =
      ρ ^ (2 * Δ - 2) * ‖wedge (magneticExtension K) Δ (ρ • v)‖ := by
  rw [smul_smul, mul_assoc ρ, mul_inv_cancel₀ hm.ne', mul_one, Real.mul_rpow hρ.le hm.le,
    ← mul_assoc, mul_left_comm (m ^ (2 - 2 * Δ)), ← Real.rpow_add hm,
    show 2 - 2 * Δ + (2 * Δ - 2) = 0 by ring, Real.rpow_zero, mul_one]

private theorem size_continuousAt {w : Config 2 2} (hw : ∀ i, w i ≠ 0) (Δ : ℝ) :
    ContinuousAt (size Δ (n := 2)) w := by
  have h (i : Fin 2) : ContinuousAt (fun v : Config 2 2 => radius (v i) ^ (2 * Δ)) w :=
    ((continuous_radius.comp (continuous_apply i)).continuousAt).rpow_const
      (.inl (radius_pos (hw i)).ne')
  have hs : size Δ (n := 2) = fun v : Config 2 2 =>
      radius (v 0) ^ (2 * Δ) * radius (v 1) ^ (2 * Δ) := by
    funext v
    rw [size, Fin.prod_univ_two]
  rw [hs]
  exact (h 0).mul (h 1)

theorem seen_decay (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h₀ : HasSpinOne (K 4) Δ 0) {r : ℝ} (hr : 0 < r) {y : Config 2 2}
    (hi : Function.Injective y) (hy : ∀ i, y i ≠ 0) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝[>] 0))
    {Y : ℕ → Config 2 2} (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun k => size Δ (seen (ρ k) (Y k)) * r ^ (2 * Δ) * (ρ k ^ (2 * Δ - 2) *
      ‖wedge (magneticExtension K) Δ (ρ k • (r • seen (ρ k) (Y k)))‖)) atTop (𝓝 0) := by
  obtain ⟨ht, hp⟩ := tendsto_nhdsWithin_iff.mp hρ
  have hseen := seen_limit hy ht hY
  have hw (i : Fin 2) : (inversion ∘ y) i ≠ 0 := inv_ne (hy i)
  obtain ⟨m, hm, hgood⟩ := shrink_good (Insertion.Radial.inv_injective.comp hi) hw hr
  have hτ : Tendsto (fun k => ρ k * m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.mul_const m, hp.mono fun k hk => mul_pos hk hm⟩
  have hmag (l : Fin 4 → Fin 2) (x : Config 2 4) (_ : Function.Injective x) :
      magneticExtension K 4 (.inl ∘ l) x = K 4 l x := congrFun (magneticExtension_spin K 4 l) x
  have hv : Tendsto (fun k => m⁻¹ • (r • seen (ρ k) (Y k))) atTop
      (𝓝 (m⁻¹ • (r • (inversion ∘ y)))) := (hseen.const_smul r).const_smul m⁻¹
  have hs := wedge_small hc hmag h₀ hgood hτ hv
  have hz : Tendsto (fun k => size Δ (seen (ρ k) (Y k))) atTop (𝓝 (size Δ (inversion ∘ y))) :=
    (size_continuousAt hw Δ).tendsto.comp hseen
  have hall := (hz.mul_const (r ^ (2 * Δ))).mul (hs.const_mul (m ^ (2 - 2 * Δ)))
  rw [mul_zero, mul_zero] at hall
  refine hall.congr' (hp.mono fun k hk => ?_)
  rw [rescale hk hm]

/-- The coefficient of the leading power is small on compact sets. -/
theorem visible_small (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h₀ : HasSpinOne (K 4) Δ 0) {r : ℝ} (hr : 0 < r) {A : Set (Config 2 2)} (hA : IsCompact A)
    (hi : ∀ y ∈ A, Function.Injective y) (hu : ∀ y ∈ A, ∀ i, 0 < y i 0) (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ y ∈ A, visible K Δ cubeCenter r (ρ⁻¹ • y) ≤ ε * ρ ^ (2 + 2 * Δ) := by
  by_contra hfail
  obtain ⟨ρ, hρ, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hfail)
  push Not at hbad
  choose Y hYA hY using hbad
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hA.tendsto_subseq hYA
  have hne (i : Fin 2) : y i ≠ 0 := fun he => by
    have h := hu y hy i
    rw [he] at h
    exact lt_irrefl _ h
  have hs := seen_decay hc h₀ hr (hi y hy) hne (hρ.comp hφ.tendsto_atTop) hlim
  obtain ⟨k, hk, hk'⟩ := ((hs.eventually_lt_const hε).and
    (hφ.tendsto_atTop.eventually (tendsto_nhdsWithin_iff.mp hρ).2)).exists
  have hρk : 0 < ρ (φ k) := hk'
  have hn (i : Fin 2) : Y (φ k) i - ρ (φ k) • cubeCenter ≠ 0 := fun he => by
    have h₁ := congrFun he 0
    have h₂ := hu _ (hYA (φ k)) i
    simp only [cubeCenter, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      Pi.zero_apply] at h₁
    linarith
  refine (hY (φ k)).not_ge ?_
  rw [visible_seen K Δ hρk hn, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hk.le (Real.rpow_nonneg hρk.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
