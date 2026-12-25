module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Separate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Norm

/-! The form with one pair at a fixed bump and the other pair in a large ball grows at most
with the fourth power of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace
open scoped ContDiff Laplacian

variable {S : Form} {ρ F G : Space → ℝ}

/-- A nonnegative bump whose dilations of equal mass differ by Laplacians. -/
structure Seed (ρ : Space → ℝ) : Prop where
  smooth : Smooth ρ
  nonneg : ∀ x, 0 ≤ ρ x
  far : ∀ x, ρ x ≠ 0 → ‖x‖ ≤ 4
  low : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ 3 → 1 ≤ ρ x
  source : ∀ s : ℝ, 0 < s → ∃ q : Space → ℝ, Core (max 1 s⁻¹ * 4) q ∧
    Δ q = fun x => s^3 * ρ (s • x - 0) - ρ x

theorem exists_seed : ∃ ρ : Space → ℝ, Seed ρ := by
  obtain ⟨φ,A,V,h⟩ := exists_bulge (a := 1/4) (c := 1/3) (d := 1) (b := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hs := h.smooth_wave (by norm_num) (by norm_num)
  have h81 : Smooth fun x => 81 * wave φ x :=
    ⟨contDiff_const.mul hs.smooth,hs.compact.mul_left (f := fun _ => (81:ℝ))⟩
  refine ⟨fun x => 81 * wave φ x,h81,fun x => mul_nonneg (by norm_num) (h.nonneg x),fun x hx => ?_,
    fun x h1 h3 => ?_,fun s ps => ?_⟩
  · exact (h.far (by norm_num) (right_ne_zero_of_mul hx)).trans (by norm_num)
  · have := h.lower (by norm_num) (by norm_num) (x := x) (by simpa using h1) (by simpa using h3)
    linarith
  · obtain ⟨q,hq,_,lq⟩ := h.source (by norm_num) (by norm_num) ps
    refine ⟨fun x => 81 * q x,⟨⟨contDiff_const.mul hq.smooth.smooth,
      hq.smooth.compact.mul_left (f := fun _ => (81:ℝ))⟩,fun x hx =>
        (hq.inside x (right_ne_zero_of_mul hx)).trans_eq (by norm_num)⟩,?_⟩
    have h1 : (fun x => 81 * q x) = (81:ℝ) • q := rfl
    funext x
    rw [h1,laplacian_smul _ (hq.smooth.smooth.contDiffAt.of_le (by simp)),lq,smul_eq_mul]
    ring

theorem Core.window {r : ℝ} {p : Space → ℝ} (hp : Core r p) : Window (Δ p) :=
  hp.smooth.laplacian.window

theorem zoom_window (n : ℕ) (hF : Window F) : Window (zoom n F) := hF.affine (by positivity) 0

/-- A large dilation of the seed is the seed up to a Laplacian near the origin. -/
theorem seed_zoom (hρ : Seed ρ) (n : ℕ) :
    ∃ q : Space → ℝ, Core 4 q ∧ zoom n ρ = (1/8:ℝ)^n • (ρ + Δ q) := by
  obtain ⟨q,hq,lq⟩ := hρ.source (2^n) (by positivity)
  rw [max_eq_left (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))),one_mul] at hq
  refine ⟨q,hq,funext fun x => ?_⟩
  have h8 : (1/8:ℝ)^n * (2^n)^3 = 1 := by
    rw [← pow_mul,mul_comm n,pow_mul,← mul_pow]; norm_num
  simp only [Pi.smul_apply,Pi.add_apply,lq,smul_eq_mul,zoom]
  linear_combination (-ρ ((2:ℝ)^n • x - 0)) * h8

/-- Laplacians separated from the other pair can be dropped. -/
theorem drop (hS : Homogeneous S) (hs : Separate S) {q : Space → ℝ} (hF : Window F)
    (hG : Window G) (pG : ∀ x, 0 ≤ G x) (hq : Smooth q) {δ : ℝ} (hδ : 0 < δ)
    (sep : ∀ x y, q y ≠ 0 → G x ≠ 0 → δ ≤ ‖x - y‖) :
    S (F + Δ q) (F + Δ q) G G = S F F G G := by
  have wq := hq.laplacian.window
  have h1 {u : Space → ℝ} (hu : Window u) : S (Δ q) u G G = 0 :=
    hs q u G G hq hu hG hG pG pG δ hδ fun x y hy hx => sep x y hy (hx.elim id id)
  have h2 : S F (Δ q) G G = 0 := by rw [hS.swap]; exact h1 hF
  simp only [map_add,LinearMap.add_apply]
  rw [h1 hF,h1 wq,h2]
  ring

/-- The bound by the fourth power of the radius. -/
theorem exists_growth (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, S (disk (8*2^n)) (disk (8*2^n)) ρ ρ ≤ C * 16^n := by
  have wρ := hρ.smooth.window
  let G : Space → ℝ := disk 16 - disk 8
  have wG : Window G := (disk_window 16).sub (disk_window 8)
  have pG (x : Space) : 0 ≤ G x := sub_nonneg.mpr (disk_mono (by norm_num) x)
  have sG (x : Space) (hx : G x ≠ 0) : 8 ≤ ‖x‖ := by
    by_contra hn
    have hn := (not_le.mp hn).le
    exact hx (by simp only [G,Pi.sub_apply]; rw [disk_one hn,disk_one (by linarith),sub_self])
  let R (n : ℕ) (x : Space) : ℝ := G (((2:ℝ)^n)⁻¹ • x - 0)
  have h2 (n : ℕ) : (0:ℝ) < 2^n := by positivity
  have wR (n : ℕ) : Window (R n) := wG.affine (inv_ne_zero (h2 n).ne') 0
  have zR (n : ℕ) : zoom n (R n) = G := funext fun x => by
    simp only [zoom,R,sub_zero]
    rw [inv_smul_smul₀ (h2 n).ne']
  have eR (n : ℕ) : S (R n) (R n) ρ ρ = 16^n * S G G ρ ρ := by
    obtain ⟨q,hq,eq⟩ := seed_zoom hρ n
    have h1 : S (R n) (R n) ρ ρ = 1024^n * S (zoom n (R n)) (zoom n (R n)) (zoom n ρ) (zoom n ρ) :=
      dilate hS n (wR n) (wR n) wρ wρ
    have h3 := drop hS hs wρ wG pG hq.smooth (δ := 4) (by norm_num) fun x y hy hx => by
      have := norm_sub_norm_le x y
      linarith [sG x hx,hq.inside y hy]
    rw [h1,zR,eq]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [hS.pair G G,h3,hS.pair ρ ρ,← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
    norm_num
  have step (n : ℕ) : disk (8*2^(n+1)) = disk (8*2^n) + R n := funext fun x => by
    have h3 : ‖((2:ℝ)^n)⁻¹ • x‖ = (2^n)⁻¹ * ‖x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (h2 n)).le]
    have h4 : (‖((2:ℝ)^n)⁻¹ • x‖ ≤ 16) = (‖x‖ ≤ 8*2^(n+1)) := by
      rw [h3,inv_mul_le_iff₀ (h2 n),pow_succ]; congr 1; ring
    have h5 : (‖((2:ℝ)^n)⁻¹ • x‖ ≤ 8) = (‖x‖ ≤ 8*2^n) := by
      rw [h3,inv_mul_le_iff₀ (h2 n)]; congr 1; ring
    simp only [R,G,disk,Pi.add_apply,Pi.sub_apply,sub_zero,h4,h5]
    ring
  set a := √(S (disk 8) (disk 8) ρ ρ)
  set c := √(S G G ρ ρ)
  have key (n : ℕ) : √(S (disk (8*2^n)) (disk (8*2^n)) ρ ρ) ≤ (a+c) * 4^n := by
    induction n with
    | zero => simp only [pow_zero,mul_one]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    | succ n ih =>
      rw [step]
      refine (sqrt_add hS.toPositive (disk_window _) (wR n) wρ wρ hρ.nonneg hρ.nonneg).trans ?_
      have h4 : √(S (R n) (R n) ρ ρ) = 4^n * c := by
        rw [eR,Real.sqrt_mul (by positivity),show (16:ℝ)^n = (4^n)^2 by
          rw [← pow_mul,mul_comm,pow_mul]; norm_num,Real.sqrt_sq (by positivity)]
      have pa : 0 ≤ a * 4^n := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
      have pc : 0 ≤ c * 4^n := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
      rw [h4,pow_succ]
      linarith
  refine ⟨(a+c)^2,sq_nonneg _,fun n => ?_⟩
  have h5 := Real.sqrt_le_iff.mp (key n)
  refine h5.2.trans_eq ?_
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
