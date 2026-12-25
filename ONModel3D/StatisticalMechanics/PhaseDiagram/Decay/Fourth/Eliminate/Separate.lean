module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Energy

/-! The form vanishes when one window is the Laplacian of a function whose support is
separated from the two windows of the other pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter MeasureTheory
open scoped ContDiff Laplacian Topology

variable {S : Form} {p q g h k F : Space → ℝ}

/-- One Laplacian separated from the other pair annihilates the form. -/
def Separate (S : Form) : Prop :=
  ∀ q g h k : Space → ℝ, Smooth q → Window g → Window h → Window k → (∀ x, 0 ≤ h x) →
    (∀ x, 0 ≤ k x) → ∀ δ : ℝ, 0 < δ → (∀ x y, q y ≠ 0 → h x ≠ 0 ∨ k x ≠ 0 → δ ≤ ‖x - y‖) →
      S (Δ q) g h k = 0

/-- The law of a null bump. -/
def Null (S : Form) (p : Space → ℝ) : Prop :=
  ∀ F : Space → ℝ, Window F → (∀ x, 0 ≤ F x) → (∀ x, F x ≠ 0 → 2 ≤ ‖x‖) → S (Δ p) (Δ p) F F = 0

theorem Null.near (hS : Homogeneous S) (hp : Smooth p) (hn : Null S p) (n : ℕ) (hF : Window F)
    (pF : ∀ x, 0 ≤ F x) (sF : ∀ x, F x ≠ 0 → 2 * (1/2)^n ≤ ‖x‖) :
    S (Δ (zoom n p)) (Δ (zoom n p)) F F = 0 := by
  have h2 : (0:ℝ) < 2^n := by positivity
  let G : Space → ℝ := fun x => F (((2:ℝ)^n)⁻¹ • x - 0)
  have hG : Window G := hF.affine (inv_ne_zero h2.ne') 0
  have he : zoom n G = F := funext fun x => by
    simp only [zoom,G,sub_zero]
    rw [inv_smul_smul₀ h2.ne']
  have h1 := hn G hG (fun x => pF _) fun x hx => by
    have := sF _ hx
    rw [sub_zero,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h2).le,one_div_pow,one_div,
      mul_comm] at this
    exact le_of_mul_le_mul_left this (inv_pos.mpr h2)
  rw [dilate hS n hp.laplacian.window hp.laplacian.window hG hG] at h1
  have h3 := (mul_eq_zero.mp h1).resolve_left (by positivity)
  rw [laplace_zoom hp]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have h4 : S (zoom n (Δ p)) (zoom n (Δ p)) F F = 0 := by
    rw [← he]; exact h3
  rw [h4]; ring

theorem Null.shift (hS : Homogeneous S) (hp : Smooth p) (hn : Null S p) (n : ℕ) (hg : Window g)
    (hF : Window F) (pF : ∀ x, 0 ≤ F x) (y : Space)
    (sF : ∀ x, F x ≠ 0 → 3 * (1/2)^n ≤ ‖x - y‖) :
    S (fun x => (Δ (zoom n p)) (x - y)) g F F = 0 := by
  have sz : Smooth (zoom n p) := hp.affine (by positivity) 0
  have h2 : (0:ℝ) < (1/2)^n := by positivity
  obtain ⟨a,ha⟩ := exists_dyadic y
  have hc := ((shift_continuous hS sz.laplacian hg hF hF).tendsto y).comp ha
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
  filter_upwards [ha.eventually (Metric.ball_mem_nhds y h2)] with m hm
  have hm : ‖dyadic m (a m) - y‖ < (1/2)^n := by rwa [← dist_eq_norm]
  set d := dyadic m (a m)
  have hG : Window fun x => F (x + d) := by
    simpa [sub_neg_eq_add] using hF.affine one_ne_zero (-d)
  have h3 := hn.near hS hp n hG (fun x => pF _) fun x hx => by
    have h4 := sF _ hx
    have h5 : x + d - y = x + (d - y) := by abel
    rw [h5] at h4
    linarith [norm_add_le x (d - y)]
  have wz := sz.laplacian.window
  rw [← slide hS m (a m) wz wz hG hG] at h3
  simp only [d,sub_add_cancel] at h3
  have h6 := hS.cauchy (sz.laplacian.shifted (dyadic m (a m))).window hg hF hF pF pF
  rw [h3,Real.sqrt_zero,zero_mul] at h6
  exact (abs_nonpos_iff.mp h6).symm

theorem Null.separate_self (hS : Homogeneous S) (hp : Core 1 p) (hn : Null S p)
    (ip : 0 < ∫ x, p x) (hq : Smooth q) (hg : Window g) (hF : Window F) (pF : ∀ x, 0 ≤ F x)
    {δ : ℝ} (hδ : 0 < δ) (sep : ∀ x y, q y ≠ 0 → F x ≠ 0 → δ ≤ ‖x - y‖) :
    S (Δ q) g F F = 0 := by
  let K (y : Space) : ℝ := S (fun x => (Δ q) (x - y)) g F F
  have hK : Continuous K := shift_continuous hS hq.laplacian hg hF hF
  have h1 := concentrate hp hK
  have h2 : ∀ᶠ n : ℕ in atTop, 3 * (1/2:ℝ)^n < δ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul 3
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  have h3 : ∀ᶠ n : ℕ in atTop, (0:ℝ) = 8^n * ∫ y, zoom n p y * K y := by
    filter_upwards [h2] with n hn'
    have sz : Smooth (zoom n p) := hp.smooth.affine (by positivity) 0
    rw [← form_blend hS sz hq.laplacian hg hF hF,← laplace_blend sz hq,blend_comm,
      laplace_blend hq sz,form_blend hS hq sz.laplacian hg hF hF]
    refine (mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun y => ?_))).symm
    by_cases hy : q y = 0
    · simp [hy]
    · have := hn.shift hS hp.smooth n hg hF pF y fun x hx => hn'.le.trans (sep x y hy hx)
      simp only [this,mul_zero,Pi.zero_apply]
  have h4 := tendsto_nhds_unique (tendsto_const_nhds.congr' h3) h1
  have h5 := (mul_eq_zero.mp h4.symm).resolve_right ip.ne'
  simpa only [K,sub_zero] using h5

/-- The annihilation law (★). -/
theorem separate (hS : Homogeneous S) (ho : Outer S) (hl : Local S) : Separate S := by
  obtain ⟨p,hp,ip,hn⟩ := exists_null hS ho hl
  intro q g h k hq hg hh hk ph pk δ hδ sep
  have hF := hh.add hk
  have h1 := Null.separate_self hS (hp.mono (by norm_num)) hn ip hq hq.laplacian.window hF
    (fun x => add_nonneg (ph x) (pk x)) hδ fun x y hy hx => sep x y hy (by
      by_contra hc
      push Not at hc
      exact hx (by rw [Pi.add_apply,hc.1,hc.2,add_zero]))
  have wq := hq.laplacian.window
  have h2 := hS.mono wq hh hk hF hF ph pk (fun x => le_add_of_nonneg_right (pk x))
    fun x => le_add_of_nonneg_left (ph x)
  have h3 := hS.cauchy wq hg hh hk ph pk
  rw [Real.sqrt_eq_zero_of_nonpos (h2.trans h1.le),zero_mul] at h3
  exact abs_nonpos_iff.mp h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
