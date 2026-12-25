module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Inverse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Change

/-! Radial windows outside the unit ball. In the form with two Laplacians near the origin
such a window only enters through its mass and through its potential near the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter
open scoped ContDiff Laplacian Topology

variable {S : Form} {p q h k : Space → ℝ} {φ ψ : ℝ → ℝ} {A V B W r : ℝ}

/-- A smooth function supported in a ball about the origin. -/
structure Core (r : ℝ) (p : Space → ℝ) : Prop where
  smooth : Smooth p
  inside : ∀ x, p x ≠ 0 → ‖x‖ ≤ r

/-- A smooth function supported outside the unit ball. -/
structure Shell (k : Space → ℝ) : Prop where
  smooth : Smooth k
  outside : ∀ x, k x ≠ 0 → 1 ≤ ‖x‖

/-- The dilation of a window by a power of two. -/
def zoom (n : ℕ) (p : Space → ℝ) (x : Space) : ℝ := p ((2:ℝ)^n • x - 0)

theorem zoom_zero (p : Space → ℝ) : zoom 0 p = p := funext fun x => by simp [zoom]

theorem zoom_succ (n : ℕ) (p : Space → ℝ) : zoom (n+1) p = zoom 1 (zoom n p) := funext fun x => by
  simp only [zoom,sub_zero,pow_one,smul_smul]
  rw [pow_succ]

theorem Core.mono (hp : Core r p) {s : ℝ} (h : r ≤ s) : Core s p :=
  ⟨hp.smooth,fun x hx => (hp.inside x hx).trans h⟩

theorem Core.dilate (hp : Core r p) (n : ℕ) : Core (r/2^n) (zoom n p) := by
  refine ⟨hp.smooth.affine (by positivity) 0,fun x hx => ?_⟩
  have := hp.inside _ hx
  rw [sub_zero,norm_smul,Real.norm_of_nonneg (by positivity)] at this
  rwa [le_div_iff₀' (by positivity)]

theorem laplace_zoom (hp : Smooth p) (n : ℕ) : Δ (zoom n p) = (4:ℝ)^n • zoom n (Δ p) := by
  funext x
  refine (Propagate.laplace_affine hp.smooth _ 0 x).trans ?_
  rw [← pow_mul,mul_comm n,pow_mul]
  norm_num [zoom]

/-- A profile of a radial window: affine for all points in the unit ball. -/
structure Profile (φ : ℝ → ℝ) (A V : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  near : ∃ a, 0 < a ∧ ∀ u ≤ a, φ u = 0
  far : ∀ u, 1 ≤ u → φ u = A * u - V

theorem Profile.combine (hφ : Profile φ A V) (hψ : Profile ψ B W) (c : ℝ) :
    Profile (fun u => φ u - c * ψ u) (A - c * B) (V - c * W) := by
  obtain ⟨a,pa,ha⟩ := hφ.near
  obtain ⟨b,pb,hb⟩ := hψ.near
  refine ⟨hφ.smooth.sub (contDiff_const.mul hψ.smooth),⟨min a b,lt_min pa pb,fun u hu => ?_⟩,
    fun u hu => ?_⟩
  · rw [ha u (hu.trans (min_le_left _ _)),hb u (hu.trans (min_le_right _ _))]; ring
  · rw [hφ.far u hu,hψ.far u hu]; ring

theorem wave_combine (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) :
    wave (fun u => φ u - c * ψ u) = wave φ - c • wave ψ := by
  have h1 {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
      deriv (fun u => φ u - c * ψ u) = fun u => deriv φ u - c * deriv ψ u := funext fun u =>
    (((hφ.differentiable (by simp) u).hasDerivAt).sub
      (((hψ.differentiable (by simp) u).hasDerivAt).const_mul c)).deriv
  funext x
  simp only [wave,h1 hφ hψ,h1 (deriv_smooth hφ) (deriv_smooth hψ),Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  ring

theorem Profile.second_near (hφ : Profile φ A V) :
    ∃ a, 0 < a ∧ ∀ u ≤ a, deriv (deriv φ) u = 0 := by
  obtain ⟨a,pa,ha⟩ := hφ.near
  refine ⟨a/2,by positivity,fun u hu => second_zero_of_eventually (c := 0) (d := 0) ?_⟩
  filter_upwards [Iio_mem_nhds (show u < a by linarith)] with v hv
  rw [ha v (le_of_lt hv)]; ring

theorem Profile.second_far (hφ : Profile φ A V) {u : ℝ} (hu : 1 < u) :
    deriv (deriv φ) u = 0 := by
  refine second_zero_of_eventually (c := A) (d := -V) ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  rw [hφ.far v (le_of_lt hv)]; ring

theorem one_le_of_inv {x : Space} {P : ℝ → Prop} (h0 : P 0) (h : ∀ u, 1 < u → P u)
    (hx : ¬ P ‖x‖⁻¹) : 1 ≤ ‖x‖ := by
  by_contra hn
  rcases eq_or_ne x 0 with rfl | h1
  · exact hx (by simpa using h0)
  · exact hx (h _ ((one_lt_inv₀ (norm_pos_iff.mpr h1)).mpr (not_le.mp hn)))

theorem Profile.shell (hφ : Profile φ A V) : Shell (wave φ) := by
  obtain ⟨a,pa,ha⟩ := hφ.second_near
  have hc : ContDiff ℝ ∞ fun u : ℝ => deriv (deriv φ) u * u^4 :=
    (deriv_smooth (deriv_smooth hφ.smooth)).mul (contDiff_id.pow 4)
  refine ⟨Smooth.inverse hc pa two_pos (fun u hu => by rw [ha u hu,zero_mul]) fun u hu => by
    rw [hφ.second_far (by linarith),zero_mul],fun x hx => ?_⟩
  refine one_le_of_inv (P := fun u => deriv (deriv φ) u * u^4 = 0) (by simp) (fun u hu => ?_) hx
  rw [hφ.second_far hu,zero_mul]

/-- A profile without mass and potential gives the Laplacian of an outer function. -/
theorem Profile.vanish (ho : Outer S) (hφ : Profile φ 0 0) (hp : Core (1/8) p) (hq : Core (1/8) q)
    (hk : Shell k) : S (Δ p) (Δ q) (wave φ) k = 0 := by
  obtain ⟨a,pa,ha⟩ := hφ.near
  have h1 : ∀ u, 1 ≤ u → φ u = 0 := fun u hu => by rw [hφ.far u hu]; ring
  rw [← laplace_inverse_compact hφ.smooth pa one_pos ha h1]
  refine ho _ _ _ _ hp.smooth hq.smooth (Smooth.inverse hφ.smooth pa one_pos ha h1) hk.smooth
    hp.inside hq.inside (fun x hx => ?_) hk.outside
  exact one_le_of_inv (P := fun u => φ u = 0) (ha 0 pa.le) (fun u hu => h1 u hu.le) hx

/-- A smooth step between `1/4` and `1/2`. -/
def step (u : ℝ) : ℝ := Real.smoothTransition (4*u-1)

theorem step_smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem step_zero {u : ℝ} (h : u ≤ 1/4) : step u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_one {u : ℝ} (h : 1/2 ≤ u) : step u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- An outer window with mass one and potential zero at the origin. -/
def massWave : Space → ℝ := wave fun u => u * step u

/-- An outer window with mass zero and potential one at the origin. -/
def levelWave : Space → ℝ := wave fun u => -step u

theorem mass_profile : Profile (fun u => u * step u) 1 0 :=
  ⟨contDiff_id.mul step_smooth,⟨1/4,by norm_num,fun u hu => by rw [step_zero hu,mul_zero]⟩,
    fun u hu => by rw [step_one (by linarith)]; ring⟩

theorem level_profile : Profile (fun u => -step u) 0 1 :=
  ⟨step_smooth.neg,⟨1/4,by norm_num,fun u hu => by rw [step_zero hu,neg_zero]⟩,
    fun u hu => by rw [step_one (by linarith)]; ring⟩

/-- An outer window enters by its mass and its potential. -/
theorem Profile.reduce (ho : Outer S) (hφ : Profile φ A V) (hp : Core (1/8) p)
    (hq : Core (1/8) q) (hk : Shell k) : S (Δ p) (Δ q) (wave φ) k =
      A * S (Δ p) (Δ q) massWave k + V * S (Δ p) (Δ q) levelWave k := by
  have h1 := hφ.combine mass_profile A
  have h2 := h1.combine level_profile V
  have h3 : Profile (fun u => φ u - A * (u * step u) - V * -step u) 0 0 := by
    convert h2 using 1 <;> ring
  have h4 := h3.vanish ho hp hq hk
  rw [wave_combine h1.smooth level_profile.smooth,wave_combine hφ.smooth mass_profile.smooth] at h4
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h4
  unfold massWave levelWave
  linarith

/-- The quadratic expression in the mass and the potential. -/
theorem Profile.square (hS : Homogeneous S) (ho : Outer S) (hφ : Profile φ A V)
    (hp : Core (1/8) p) (hq : Core (1/8) q) : S (Δ p) (Δ q) (wave φ) (wave φ) =
      A^2 * S (Δ p) (Δ q) massWave massWave + 2 * A * V * S (Δ p) (Δ q) massWave levelWave +
        V^2 * S (Δ p) (Δ q) levelWave levelWave := by
  have h1 := hφ.reduce ho hp hq mass_profile.shell
  have h2 := hφ.reduce ho hp hq level_profile.shell
  have h3 := hS.swap_right (Δ p) (Δ q) levelWave massWave
  unfold massWave levelWave at h1 h2 h3 ⊢
  rw [hφ.reduce ho hp hq hφ.shell]
  unfold massWave levelWave
  rw [hS.swap_right _ _ (wave fun u => u * step u) (wave φ),
    hS.swap_right _ _ (wave fun u => -step u) (wave φ),h1,h2,h3]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
