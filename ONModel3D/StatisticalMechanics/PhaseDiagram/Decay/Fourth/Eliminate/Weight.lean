module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Wave

/-! The behaviour of the form with two Laplacians near the origin under dilations of the
inner pair, for the outer windows of unit mass and of unit potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace
open scoped ContDiff Laplacian

variable {S : Form} {p q h k : Space → ℝ} {φ : ℝ → ℝ} {A V : ℝ}

theorem zoom_pair (hS : Homogeneous S) (hp : Smooth p) (hq : Smooth q) (hh : Window h)
    (hk : Window k) : S (Δ (zoom 1 p)) (Δ (zoom 1 q)) h k = 1/64 * S (Δ p) (Δ q)
      (fun x => h ((1/2:ℝ) • x)) (fun x => k ((1/2:ℝ) • x)) := by
  have hz (f : Space → ℝ) : (fun x : Space => zoom 1 f ((1/2:ℝ) • x)) = f := funext fun x => by
    simp [zoom,smul_smul]
  have hw {f : Space → ℝ} (hf : Window f) : Window (zoom 1 f) := hf.affine (by positivity) 0
  have := hS.scale _ _ _ _ (hw hp.laplacian.window) (hw hq.laplacian.window) hh hk
  rw [hz,hz] at this
  rw [laplace_zoom hp,laplace_zoom hq,this]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem wave_half (φ : ℝ → ℝ) :
    (fun x => wave φ ((1/2:ℝ) • x)) = wave fun u => 4 * φ (2*u) := by
  have h1 (c : ℝ) (f : ℝ → ℝ) : deriv (fun u => c * f (2*u)) = fun u => 2 * c * deriv f (2*u) :=
    funext fun u => by
      rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul]; ring
  funext x
  simp only [wave,h1,norm_smul,mul_inv]
  norm_num
  ring

theorem Profile.half (hφ : Profile φ A V) : Profile (fun u => 4 * φ (2*u)) (8*A) (4*V) := by
  obtain ⟨a,pa,ha⟩ := hφ.near
  refine ⟨contDiff_const.mul (hφ.smooth.comp (contDiff_const.mul contDiff_id)),
    ⟨a/2,by positivity,fun u hu => by rw [ha _ (by linarith),mul_zero]⟩,fun u hu => ?_⟩
  rw [hφ.far _ (by linarith)]; ring

theorem mass_zoom_one (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/8) p)
    (hq : Core (1/8) q) : S (Δ (zoom 1 p)) (Δ (zoom 1 q)) massWave massWave =
      S (Δ p) (Δ q) massWave massWave := by
  have hw := mass_profile.shell.smooth.window
  unfold massWave at hw ⊢
  rw [zoom_pair hS hp.smooth hq.smooth hw hw,wave_half,mass_profile.half.square hS ho hp hq]
  unfold massWave
  ring

theorem level_zoom_one (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/8) p)
    (hq : Core (1/8) q) : S (Δ (zoom 1 p)) (Δ (zoom 1 q)) levelWave levelWave =
      1/4 * S (Δ p) (Δ q) levelWave levelWave := by
  have hw := level_profile.shell.smooth.window
  unfold levelWave at hw ⊢
  rw [zoom_pair hS hp.smooth hq.smooth hw hw,wave_half,level_profile.half.square hS ho hp hq]
  unfold levelWave
  ring

theorem cross_zoom_one (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/8) p)
    (hq : Core (1/8) q) : S (Δ (zoom 1 p)) (Δ (zoom 1 q)) massWave levelWave =
      1/2 * S (Δ p) (Δ q) massWave levelWave := by
  have hw := mass_profile.shell.smooth.window
  have hl := level_profile.shell.smooth.window
  unfold massWave levelWave at *
  rw [zoom_pair hS hp.smooth hq.smooth hw hl,wave_half,wave_half,
    mass_profile.half.reduce ho hp hq level_profile.half.shell,mul_zero,zero_mul,add_zero,
    hS.swap_right]
  unfold massWave
  rw [level_profile.half.reduce ho hp hq mass_profile.shell,mul_zero,zero_mul,zero_add,
    hS.swap_right]
  unfold levelWave
  ring

theorem Core.zoomed {r : ℝ} (hr : 0 ≤ r) (hp : Core r p) (n : ℕ) : Core r (zoom n p) :=
  (hp.dilate n).mono (div_le_self hr (one_le_pow₀ (by norm_num)))

theorem mass_zoom (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/8) p) (hq : Core (1/8) q)
    (n : ℕ) : S (Δ (zoom n p)) (Δ (zoom n q)) massWave massWave =
      S (Δ p) (Δ q) massWave massWave := by
  induction n with
  | zero => rw [zoom_zero,zoom_zero]
  | succ n ih =>
    rw [zoom_succ,zoom_succ n q,mass_zoom_one hS ho (hp.zoomed (by norm_num) n)
      (hq.zoomed (by norm_num) n),ih]

theorem level_zoom (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/8) p) (hq : Core (1/8) q)
    (n : ℕ) : S (Δ (zoom n p)) (Δ (zoom n q)) levelWave levelWave =
      (1/4)^n * S (Δ p) (Δ q) levelWave levelWave := by
  induction n with
  | zero => rw [zoom_zero,zoom_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [zoom_succ,zoom_succ n q,level_zoom_one hS ho (hp.zoomed (by norm_num) n)
      (hq.zoomed (by norm_num) n),ih,pow_succ']
    ring

theorem cross_zoom (hS : Homogeneous S) (ho : Outer S) (hp : Core (1/8) p) (hq : Core (1/8) q)
    (n : ℕ) : S (Δ (zoom n p)) (Δ (zoom n q)) massWave levelWave =
      (1/2)^n * S (Δ p) (Δ q) massWave levelWave := by
  induction n with
  | zero => rw [zoom_zero,zoom_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [zoom_succ,zoom_succ n q,cross_zoom_one hS ho (hp.zoomed (by norm_num) n)
      (hq.zoomed (by norm_num) n),ih,pow_succ']
    ring

/-- The form of a fixed outer window does not grow under dilations of the inner pair. -/
theorem exists_zoom_bound (hS : Homogeneous S) (ho : Outer S) (hφ : Profile φ A V)
    (hp : Core (1/8) p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      S (Δ (zoom n p)) (Δ (zoom n p)) (wave φ) (wave φ) ≤ C := by
  refine ⟨|A^2 * S (Δ p) (Δ p) massWave massWave| + |2*A*V * S (Δ p) (Δ p) massWave levelWave| +
    |V^2 * S (Δ p) (Δ p) levelWave levelWave|,by positivity,fun n => ?_⟩
  have h1 := hp.zoomed (by norm_num) n
  rw [hφ.square hS ho h1 h1,mass_zoom hS ho hp hp,cross_zoom hS ho hp hp,level_zoom hS ho hp hp]
  have h2 (c x : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : c * x ≤ |x| :=
    (mul_le_mul_of_nonneg_left (le_abs_self x) h0).trans (mul_le_of_le_one_left (abs_nonneg x) h1)
  have h3 := h2 ((1/2)^n) (2*A*V * S (Δ p) (Δ p) massWave levelWave) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have h4 := h2 ((1/4)^n) (V^2 * S (Δ p) (Δ p) levelWave levelWave) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have h5 := le_abs_self (A^2 * S (Δ p) (Δ p) massWave massWave)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
