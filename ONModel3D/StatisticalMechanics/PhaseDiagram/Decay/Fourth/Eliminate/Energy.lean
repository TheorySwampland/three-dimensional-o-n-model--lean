module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Parity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Source

/-! The energy of the inner pair in the field of an outer window vanishes. For even inner
functions it is the product of the mass, the potential and a fixed form. An outer window
with mass and potential of opposite signs bounds the energy of every density which can be
added to a fixed one, and concentrated densities have a large energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter MeasureTheory
open scoped ContDiff Laplacian Topology

variable {S : Form} {p r F : Space → ℝ} {φ : ℝ → ℝ} {A V : ℝ}

theorem level_annulus {x : Space} (hx : levelWave x ≠ 0) : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 := by
  have h0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [levelWave,wave])
  have hp := norm_pos_iff.mpr h0
  have h1 : deriv (deriv fun u => -step u) ‖x‖⁻¹ ≠ 0 := fun h => hx (by
    rw [levelWave,wave,h,zero_mul])
  constructor
  · by_contra hn
    refine h1 (second_zero_of_eventually (c := 0) (d := -1) ?_)
    filter_upwards [Ioi_mem_nhds (show (2:ℝ)⁻¹ < ‖x‖⁻¹ from inv_strictAnti₀ hp (not_le.mp hn))]
      with v hv
    rw [step_one (by rw [one_div]; exact le_of_lt hv)]; ring
  · by_contra hn
    refine h1 (second_zero_of_eventually (c := 0) (d := 0) ?_)
    filter_upwards [Iio_mem_nhds (show ‖x‖⁻¹ < (4:ℝ)⁻¹ from
      inv_strictAnti₀ (by norm_num) (not_le.mp hn))] with v hv
    rw [step_zero (by rw [one_div]; exact le_of_lt hv)]; ring

/-- A window of positive mass and potential which dominates the windows in an annulus. -/
theorem exists_outer {T : ℝ} (hT : 4 ≤ T) : ∃ φ A V, Profile φ A V ∧ 0 < A ∧ 0 < V ∧
    (∀ x, 0 ≤ wave φ x) ∧ ∀ (F : Space → ℝ) (C : ℝ), (∀ x, |F x| ≤ C) →
      (∀ x, F x ≠ 0 → 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T) → ∀ x, |F x| ≤ T^4 * C * wave φ x := by
  have pT : 0 < T := by linarith
  obtain ⟨φ,A,V,h⟩ := exists_bulge (a := (2*T)⁻¹) (c := T⁻¹) (d := 2⁻¹) (b := 1) (by positivity)
    (inv_strictAnti₀ pT (by linarith)) (inv_strictAnti₀ two_pos (by linarith)) (by norm_num)
  refine ⟨φ,A,V,h.profile (by positivity) le_rfl,h.mass,h.level,h.nonneg,fun F C hC hF x => ?_⟩
  have p0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  by_cases hx : F x = 0
  · rw [hx,abs_zero]; exact mul_nonneg (by positivity) (h.nonneg x)
  · have h1 := h.lower (inv_pos.mpr pT) (by norm_num) (x := x) (by rw [inv_inv]; exact (hF x hx).1)
      (by rw [inv_inv]; exact (hF x hx).2)
    have h2 : 1 ≤ T^4 * wave φ x := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ T^4 by positivity)
      rwa [← mul_pow,mul_inv_cancel₀ pT.ne',one_pow] at this
    calc |F x| ≤ C * 1 := by rw [mul_one]; exact hC x
      _ ≤ C * (T^4 * wave φ x) := mul_le_mul_of_nonneg_left h2 p0
      _ = _ := by ring

theorem mass_fixed (hS : Homogeneous S) (ho : Outer S) : Fixed S massWave :=
  fun _ _ hp hq _ ha => mass_move hS ho hp hq ha

theorem level_fixed (hS : Homogeneous S) (ho : Outer S) : Fixed S levelWave :=
  fun _ _ hp hq _ ha => level_move hS ho hp hq ha

theorem mass_even (hS : Homogeneous S) (ho : Outer S) (hl : Local S) (hp : Core (1/32) p)
    (ep : ∀ x, p (-x) = p x) : S (Δ p) (Δ p) massWave massWave = 0 :=
  parity hS hl mass_profile.shell (mass_fixed hS ho) (l := 1) (by norm_num)
    (fun p q hp hq n => by rw [one_pow,one_mul]; exact mass_zoom hS ho hp hq n) hp hp ep ep

theorem level_even (hS : Homogeneous S) (ho : Outer S) (hl : Local S) (hp : Core (1/32) p)
    (ep : ∀ x, p (-x) = p x) : S (Δ p) (Δ p) levelWave levelWave = 0 :=
  parity hS hl level_profile.shell (level_fixed hS ho) (l := 1/4) (by norm_num)
    (fun _ _ hp hq n => level_zoom hS ho hp hq n) hp hp ep ep

/-- For an even inner function only the product of mass and potential remains. -/
theorem even_square (hS : Homogeneous S) (ho : Outer S) (hl : Local S) (hp : Core (1/32) p)
    (ep : ∀ x, p (-x) = p x) (hφ : Profile φ A V) :
    S (Δ p) (Δ p) (wave φ) (wave φ) = 2*A*V * S (Δ p) (Δ p) massWave levelWave := by
  have h8 : Core (1/8) p := hp.mono (by norm_num)
  rw [hφ.square hS ho h8 h8,mass_even hS ho hl hp ep,level_even hS ho hl hp ep]
  ring

/-- The energy of all densities which can be added to a fixed one is bounded. -/
theorem exists_energy_bound (hS : Homogeneous S) (ho : Outer S) (hl : Local S) (hr : Window r)
    (hφ : Profile φ A V) (pA : 0 < A) (pV : 0 < V) {κ : ℝ} (pκ : 0 < κ)
    (hκ : ∀ x, |(massWave - levelWave) x| ≤ κ * wave φ x) : ∃ X : ℝ, ∀ p : Space → ℝ,
      Core (1/32) p → (∀ x, p (-x) = p x) → (∀ x, 0 ≤ (r + Δ p) x) →
        S (Δ p) (Δ p) (wave φ) (wave φ) ≤ X := by
  set f := massWave - levelWave
  have wf : Window f := mass_profile.shell.smooth.window.sub level_profile.shell.smooth.window
  have wH := hφ.shell.smooth.window
  set E := κ*κ*√(S r r (wave φ) (wave φ))
  refine ⟨2*(A*V)*|S r r f f| + (2*(A*V)*E)^2,fun p hp ep h0 => ?_⟩
  have wp := hp.smooth.laplacian.window
  have h1 : 0 ≤ S (r + Δ p) (r + Δ p) f f := by
    rw [hS.pair]; exact hS.nonneg f _ _ wf (hr.add wp) (hr.add wp) h0 h0
  have h2 : S (Δ p) (Δ p) f f = -2 * S (Δ p) (Δ p) massWave levelWave := by
    simp only [f,map_sub,LinearMap.sub_apply]
    rw [mass_even hS ho hl hp ep,level_even hS ho hl hp ep,hS.swap_right _ _ levelWave]
    ring
  have h3 := pair_small hS hr wp wH pκ pκ hκ hκ
  have h4 := even_square hS ho hl hp ep hφ
  have h5 : S (r + Δ p) (r + Δ p) f f = S r r f f + 2 * S r (Δ p) f f + S (Δ p) (Δ p) f f := by
    simp only [map_add,LinearMap.add_apply]
    rw [hS.swap (Δ p) r]
    ring
  set x := S (Δ p) (Δ p) (wave φ) (wave φ)
  set β := S (Δ p) (Δ p) massWave levelWave
  have h6 : 2*β ≤ |S r r f f| + 2*(E*√x) := by
    have := (le_abs_self _).trans h3
    have := le_abs_self (S r r f f)
    have h7 : κ*κ*(√(S r r (wave φ) (wave φ)) * √x) = E*√x := by ring
    rw [h5,h2] at h1
    linarith
  have hP : 0 < A*V := mul_pos pA pV
  have h7 : x ≤ A*V*|S r r f f| + 2*(A*V)*E*√x := by
    have := mul_le_mul_of_nonneg_left h6 hP.le
    linarith
  have h9 : ∀ x, 0 ≤ wave φ x := fun x =>
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hκ x)) pκ
  have h8 : √x^2 = x := Real.sq_sqrt (hS.nonneg _ _ _ wp wH wH h9 h9)
  nlinarith [sq_nonneg (√x - 2*(A*V)*E)]

/-- There is a bump near the origin whose Laplacian is null in the field of every outer
window. -/
theorem exists_null (hS : Homogeneous S) (ho : Outer S) (hl : Local S) :
    ∃ p : Space → ℝ, Core (1/32) p ∧ 0 < ∫ x, p x ∧ ∀ F : Space → ℝ, Window F →
      (∀ x, 0 ≤ F x) → (∀ x, F x ≠ 0 → 2 ≤ ‖x‖) → S (Δ p) (Δ p) F F = 0 := by
  obtain ⟨φ₀,A₀,V₀,h₀⟩ := exists_bulge (a := 32) (c := 64) (d := 128) (b := 256) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p,c,hp,_,ep,ip,pc,hc⟩ := h₀.exists_bump (by norm_num) (by norm_num)
  have hp : Core (1/32) p := hp.mono (by norm_num)
  have h8 : Core (1/8) p := hp.mono (by norm_num)
  have wρ : Window (wave φ₀) := (h₀.smooth_wave (by norm_num) (by norm_num)).window
  obtain ⟨φ,A,V,hφ,pA,pV,pH,dom⟩ := exists_outer (T := 4) le_rfl
  obtain ⟨M,pM,hM⟩ := (mass_profile.shell.smooth : Smooth massWave).exists_bound
  obtain ⟨L,pL,hL⟩ := (level_profile.shell.smooth : Smooth levelWave).exists_bound
  have hκ : ∀ x, |(massWave - levelWave) x| ≤ 4^4 * (M + L + 1) * wave φ x :=
    dom _ (M + L + 1) (fun x => by
      have h1 : |(massWave - levelWave) x| ≤ |massWave x| + |levelWave x| := abs_sub _ _
      have h2 : |massWave x| ≤ M := hM x
      have h3 : |levelWave x| ≤ L := hL x
      linarith) fun x hx => by
      by_cases h : massWave x = 0
      · exact level_annulus fun h' => hx (by rw [Pi.sub_apply,h,h',sub_zero])
      · exact mass_annulus h
  obtain ⟨X,hX⟩ := exists_energy_bound hS ho hl (wρ.smul c) hφ pA pV (by positivity) hκ
  have wH := hφ.shell.smooth.window
  set y := S (Δ p) (Δ p) (wave φ) (wave φ) with hy
  have key (n : ℕ) : y ≤ X * (1/2)^n := by
    have h2n : (0:ℝ) < 2^n := by positivity
    obtain ⟨q,hq,eq,lq⟩ := h₀.source (by norm_num) (by norm_num) h2n
    have hq : Core (1/32) q := hq.mono (by
      rw [max_eq_left (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))]; norm_num)
    have hz := hp.zoomed (by norm_num) n
    have ez (x : Space) : zoom n p (-x) = zoom n p x := by simp [zoom,ep]
    have hP (σ : ℝ) (hσ : |σ| ≤ 1) : S (c • Δ q + (σ*2^n) • Δ (zoom n p))
        (c • Δ q + (σ*2^n) • Δ (zoom n p)) (wave φ) (wave φ) ≤ X := by
      let P : Space → ℝ := c • q + (σ*2^n) • zoom n p
      have c1 : ContDiff ℝ ∞ (c • q) := hq.smooth.smooth.const_smul c
      have c2 : ContDiff ℝ ∞ ((σ*2^n) • zoom n p) := hz.smooth.smooth.const_smul (σ*2^n)
      have e1 : Δ P = c • Δ q + (σ*2^n) • Δ (zoom n p) := funext fun x => by
        rw [ContDiffAt.laplacian_add (c1.contDiffAt.of_le (by simp)) (c2.contDiffAt.of_le (by simp)),laplacian_smul _ (hq.smooth.smooth.contDiffAt.of_le
          (by simp)),laplacian_smul _ (hz.smooth.smooth.contDiffAt.of_le (by simp))]
        rfl
      have h1 : Core (1/32) P := by
        refine ⟨⟨c1.add c2,
          (hq.smooth.compact.smul_left (f := fun _ => c)).add
            (hz.smooth.compact.smul_left (f := fun _ => σ*2^n))⟩,fun x hx => ?_⟩
        by_cases h : q x = 0
        · refine hz.inside x fun h' => hx ?_
          simp [P,h,h']
        · exact hq.inside x h
      have h2 : ∀ x, P (-x) = P x := fun x => by simp [P,eq,ez]
      rw [← e1]
      refine hX P h1 h2 fun x => ?_
      rw [e1,lq,laplace_zoom hp.smooth]
      have h3 := hc ((2:ℝ)^n • x - 0)
      have h4 : |σ * (Δ p) ((2:ℝ)^n • x - 0)| ≤ c * wave φ₀ ((2:ℝ)^n • x - 0) := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans h3
      have h5 : (2:ℝ)^n * 4^n = (2^n)^3 := by
        rw [← mul_pow,← pow_mul,mul_comm n,pow_mul]; norm_num
      have h6 := mul_nonneg (pow_pos h2n 3).le (by linarith [neg_le_of_abs_le h4] :
        0 ≤ c * wave φ₀ ((2:ℝ)^n • x - 0) + σ * (Δ p) ((2:ℝ)^n • x - 0))
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zoom]
      refine h6.trans_eq ?_
      rw [← h5]; ring
    have h1 := hP 1 (by simp)
    have h2 := hP (-1) (by simp)
    have w1 := (hq.smooth.laplacian.window.smul (2*c))
    have h3 := hS.nonneg _ _ _ w1 wH wH pH pH
    have h4 : S (Δ (zoom n p)) (Δ (zoom n p)) (wave φ) (wave φ) = (1/2)^n * y := by
      rw [even_square hS ho hl hz ez hφ,cross_zoom hS ho h8 h8,hy,
        even_square hS ho hl hp ep hφ]
      ring
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h4]
      at h1 h2 h3
    have h5 : (2:ℝ)^n * (1/2)^n = 1 := by rw [← mul_pow]; norm_num
    have h6 : 2^n * y ≤ X := by
      have : (1 * 2^n) * ((1 * 2^n) * ((1/2)^n * y)) = 2^n * y := by
        rw [one_mul]; linear_combination (2^n * y) * h5
      have : (-1 * 2^n) * ((-1 * 2^n) * ((1/2)^n * y)) = 2^n * y := by
        linear_combination (2^n * y) * h5
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (show (0:ℝ) ≤ (1/2)^n by positivity)
    have h8 : 2^n * y * (1/2)^n = y := by linear_combination y * h5
    linarith
  have h1 : y ≤ 0 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul X
    rw [mul_zero] at this
    exact ge_of_tendsto' this key
  have h2 : 0 ≤ y := hS.nonneg _ _ _ hp.smooth.laplacian.window wH wH pH pH
  have h3 : S (Δ p) (Δ p) massWave levelWave = 0 := by
    have h4 : 2*A*V * S (Δ p) (Δ p) massWave levelWave = 0 := by
      rw [← even_square hS ho hl hp ep hφ]; exact le_antisymm h1 h2
    exact (mul_eq_zero.mp h4).resolve_left (by positivity)
  refine ⟨p,hp,ip,fun F wF pF sF => ?_⟩
  obtain ⟨K,C,hK⟩ := wF
  obtain ⟨ψ,B,W,hψ,_,_,pψ,domψ⟩ := exists_outer (T := max 4 K) (le_max_left _ _)
  have d1 := domψ F C (fun x => (hK x).1) fun x hx => ⟨sF x hx,le_trans
    (not_lt.mp fun h => hx ((hK x).2 h)) (le_max_right _ _)⟩
  have wψ := hψ.shell.smooth.window.smul ((max 4 K)^4 * C)
  have h5 := hS.mono hp.smooth.laplacian.window ⟨K,C,hK⟩ ⟨K,C,hK⟩ wψ wψ pF pF
    (fun x => (le_abs_self _).trans (d1 x)) fun x => (le_abs_self _).trans (d1 x)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,even_square hS ho hl hp ep hψ,h3,
    mul_zero] at h5
  exact le_antisymm h5 (hS.nonneg _ _ _ hp.smooth.laplacian.window ⟨K,C,hK⟩ ⟨K,C,hK⟩ pF pF)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
