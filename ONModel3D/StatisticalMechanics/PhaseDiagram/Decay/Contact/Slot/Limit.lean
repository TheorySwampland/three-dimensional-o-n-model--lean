module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Open
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Result

/-! From many slots at every site to unit amplitudes, plateau/affinity.md, passage to the
actual times. The weights of the slot inequality are a function of the fractions of
occupied slots, and the amplitudes concentrate at these fractions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory
open FixedCenter.Large.Wick Stiffness.Predict
open Affinity (paths paths_add)
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {N : ℕ+} {J : V → V → ℝ} {f : V → ℝ}
  {e : SpinSpace N} {t : ℝ}

/-- The slots: `n` at every site and one for the window. -/
abbrev Copies (V : Type) (n : ℕ) := (V × Fin n) ⊕ Unit

/-- The slots at the sites. -/
def sites (V : Type) [Fintype V] (n : ℕ) : Finset (Copies V n) := Finset.univ.map .inl

/-- The site of a slot. -/
def place (V : Type) [Nonempty V] (n : ℕ) : Copies V n → V :=
  Sum.elim Prod.fst fun _ => Classical.arbitrary V

omit [DecidableEq V] in
theorem square_sites (n : ℕ) (r : V → ℝ) :
    square (place V n) (sites V n) r = ∏ y, (r y ^ 2) ^ n := by
  simp only [square, sites, Finset.prod_map, Function.Embedding.inl_apply, place, Sum.elim_inl]
  rw [Fintype.prod_prod_type]
  simp

theorem count_le {n : ℕ} {T : Finset (Copies V n)} (hT : T ⊆ sites V n) (y : V) :
    count (place V n) T y ≤ n := by
  calc _ ≤ ((sites V n).filter fun s => place V n s = y).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hT)
    _ ≤ ((Finset.univ : Finset (Fin n)).map
          ⟨fun k => (.inl (y, k) : Copies V n), fun a b h => by simpa using h⟩).card := by
        refine Finset.card_le_card fun s hs => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
        obtain ⟨⟨x, k⟩, -, rfl⟩ := Finset.mem_map.mp h1
        obtain rfl : x = y := h2
        exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    _ = n := by simp

/-- The average of a function over the amplitudes with `n` slots at every site. -/
def center (n : ℕ) (g : (V → ℝ) → ℝ) : ℝ := (∫ r, peak 1 r ^ n * g r) / ∫ r : V → ℝ, peak 1 r ^ n

omit [DecidableEq V] in
theorem exists_center (n : ℕ) : ∃ k : ℝ, 0 ≤ k ∧ ∀ g : (V → ℝ) → ℝ,
    center n g = k * moment (fun _ => 2 * n) (place V n) (sites V n) g := by
  obtain ⟨k, hk, h⟩ := peak_pow (V := V) (ρ := 1) (fun _ => zero_lt_one) n
  refine ⟨k / ∫ r : V → ℝ, peak 1 r ^ n, div_nonneg hk.le
    (integral_nonneg fun r => pow_nonneg (peak_nonneg _ r) n), fun g => ?_⟩
  rw [center, moment, div_mul_eq_mul_div, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [h r, square_sites, Pi.one_apply, one_pow, div_one]
  ring

/-- The limit of the slot inequality at unit amplitudes, for every admissible weight. -/
theorem limit_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hf : ∀ x, 0 ≤ f x) (he : ‖e‖ = 1) (ht : 0 < t) {K : (V → ℝ) → ℝ} (hK : UniformContinuous K)
    (hK' : UniformContinuous fun q => (K q)⁻¹) {B : ℝ} (hB : ∀ q, K q ≤ B)
    (hB' : ∀ q, (K q)⁻¹ ≤ B) (hK0 : ∀ q, 0 < K q) :
    let Z := fun s => vacuum J (field e f s)
    √(Z 0 1 / Z t 1) * opens J f (Z t) 1 ≤
      opens J f (fun r => (K (fun y => r y ^ 2) * Z t r + (K fun y => r y ^ 2)⁻¹ * Z 0 r) / 2) 1 := by
  intro Z
  -- one growth rate for all functions
  set l : ℝ := 4 * ∑ i, rate J i + 1 with hl
  have hr0 := rate_nonneg hJ0
  have hrs (i : V) : rate J i ≤ ∑ i, rate J i :=
    Finset.single_le_sum (fun i _ => hr0 i) (Finset.mem_univ i)
  have hl0 : 0 < l := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hr0 i; linarith
  have hr (i : V) : 4 * rate J i ≤ l := by linarith [hrs i]
  have hr1 (i : V) : rate J i + 1 ≤ l := by linarith [hrs i, hr0 i]
  have hrl (i : V) : rate J i ≤ l := by linarith [hr1 i]
  have hZ0 (s : ℝ) (r : V → ℝ) : 0 ≤ Z s r := vacuum_nonneg r
  choose c hc hZc using fun s => vacuum_le_major (h := field e f s) (N := N) hJ hJ0 hr1
  have hm := tame_major (V := V) N l
  have hZt (s : ℝ) : Tame (fun _ => l) (Z s) :=
    (hm.const_mul (c s)).of_abs_le continuous_vacuum fun r => by
      rw [abs_of_nonneg (hZ0 s r)]; exact (hZc s r).trans (le_abs_self _)
  let sq (r : V → ℝ) : V → ℝ := fun y => r y ^ 2
  have hsq : Continuous sq := continuous_pi fun y => (continuous_apply y).pow 2
  have hB0 : 0 ≤ B := (hK0 0).le.trans (hB 0)
  have hKZ {F : (V → ℝ) → ℝ} (hF : Continuous F) (h0 : ∀ q, 0 ≤ F q) (h1 : ∀ q, F q ≤ B) (s : ℝ) :
      Tame (fun _ => l) fun r => F (sq r) * Z s r :=
    ((hZt s).const_mul B).of_abs_le ((hF.comp hsq).mul (hZt s).1) fun r => by
      rw [abs_mul, abs_mul, abs_of_nonneg (h0 _), abs_of_nonneg hB0]
      exact mul_le_mul_of_nonneg_right (h1 _) (abs_nonneg _)
  have hi0 (q : V → ℝ) : 0 ≤ (K q)⁻¹ := (inv_pos.mpr (hK0 q)).le
  have t1 := hKZ hK.continuous (fun q => (hK0 q).le) hB t
  have t0 := hKZ hK'.continuous hi0 hB' 0
  set Φ : (V → ℝ) → ℝ := fun r => (K (sq r) * Z t r + (K (sq r))⁻¹ * Z 0 r) / 2 with hΦ
  have hΦt : Tame (fun _ => l) Φ := by
    refine ((t1.add t0).const_mul (1 / 2)).of_abs_le ((t1.1.add t0.1).div_const 2) fun r =>
      le_of_eq (congrArg _ ?_)
    simp only [hΦ]; ring
  have hΦ0 (r : V → ℝ) : 0 ≤ Φ r := div_nonneg (add_nonneg (mul_nonneg (hK0 _).le (hZ0 t r))
    (mul_nonneg (hi0 _) (hZ0 0 r))) zero_le_two
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- the error allowed in the replacement of the weights
  set b : ℝ := opens J f (major N l) 1 with hb
  have hb0 : 0 ≤ b := opens_nonneg hJ0 hf (major_nonneg l) 1
  set δ : ℝ := ε / ((c t + c 0) / 2 * b + 1) with hδ
  have hcc : 0 ≤ (c t + c 0) / 2 := by linarith [hc t, hc 0]
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hrep := (eventually_replace (N := N) hl0.le hK (B := B)
    (fun q => by rw [abs_of_pos (hK0 q)]; exact hB q) hδ0).and
      ((eventually_replace (N := N) hl0.le hK' (B := B)
        (fun q => by rw [abs_of_nonneg (hi0 q)]; exact hB' q) hδ0).and
          (tendsto_natCast_atTop_atTop.eventually_gt_atTop l))
  have hlim {g : (V → ℝ) → ℝ} (hg : Tame (fun _ => l) g) (ha : ∀ r : V → ℝ, g (fun x => |r x|) = g r) :
      Tendsto (fun n => center n g) atTop (𝓝 (g 1)) :=
    tendsto_peak (ρ := 1) (fun _ => zero_lt_one) (fun _ => hl0.le) hg ha
  have aZ (s : ℝ) (r : V → ℝ) : Z s (fun x => |r x|) = Z s r := shell_abs r
  have am (r : V → ℝ) : major N l (fun x => |r x|) = major N l r := by
    simp [major, radius, radial, bell]
  have aΦ (r : V → ℝ) : Φ (fun x => |r x|) = Φ r := by simp only [hΦ, sq, sq_abs, aZ]
  have o1 := hlim (opens_tame (f := f) hJ0 hl0 hr (hZt t)) (opens_abs (aZ t))
  have o2 := hlim (opens_tame (f := f) hJ0 hl0 hr hΦt) (opens_abs aΦ)
  have o3 := hlim (opens_tame (f := f) hJ0 hl0 hr hm) (opens_abs am)
  have z1 := hlim (hZt t) (aZ t)
  have z0 := hlim (hZt 0) (aZ 0)
  have hZ1 : 0 < Z t 1 := vacuum_pos fun _ => one_ne_zero
  have hg0 : Tendsto (fun n : ℕ => (∑ x, f x) ^ 2 / (2 * (n:ℝ) - l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-l)
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  have left : Tendsto (fun n => √(center n (Z 0) / center n (Z t)) *
      (center n (opens J f (Z t)) - (∑ x, f x) ^ 2 / (2 * (n:ℝ) - l) * center n (Z t))) atTop
        (𝓝 (√(Z 0 1 / Z t 1) * (opens J f (Z t) 1 - 0 * Z t 1))) :=
    ((z0.div z1 hZ1.ne').sqrt).mul (o1.sub (hg0.mul z1))
  have right := o2.add (o3.const_mul (δ * ((c t + c 0) / 2)))
  rw [zero_mul, sub_zero] at left
  refine (le_of_tendsto_of_tendsto left right ?_).trans (add_le_add_right ?_ _)
  swap
  · rw [hδ, ← hb, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hrep] with n ⟨h1, h2, hn⟩
  -- the inequality with n slots at every site
  obtain ⟨k, hk, hck⟩ := exists_center (V := V) n
  have hd (y : V) : l < (fun _ : V => 2 * (n:ℝ)) y := by
    change l < 2 * (n:ℝ); linarith
  obtain ⟨G, hG, L, hL, hLG⟩ := exists_inverse (d := fun _ : V => 2 * (n:ℝ)) hJ hJ0
    fun y => (hrl y).trans_lt (hd y)
  have hG0 (x y : V) : 0 ≤ G x y := ge_of_tendsto (hLG x y) (.of_forall fun n => by
    rw [blend_eq_sum]
    exact List.sum_nonneg fun a ha => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (hL n y' hy' _) (hL n y' hy' _))
  have hGs (x y : V) : G x y = G y x := tendsto_nhds_unique (hLG x y) (by
    simpa only [blend_comm] using hLG y x)
  have hβ (a : Copies V n) : 0 ≤ ∑ y, G (place V n a) y * f y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hG0 _ _) (hf y)
  have hC (a a' : Copies V n) : 0 ≤ 2 * G (place V n a) (place V n a') :=
    mul_nonneg zero_le_two (hG0 _ _)
  have ho : (.inr () : Copies V n) ∉ sites V n := by simp [sites]
  let q (T : Finset (Copies V n)) : V → ℝ := fun y => (count (place V n) T y : ℝ) / n
  have hmain := amplitude_le hJ hJ0 (fun y => (hrl y).trans_lt (hd y)) hG hL hLG hf he ht
    (place V n) (sites V n) (r := fun T => K (q T)) fun T => hK0 _
  have hpm {g : (V → ℝ) → ℝ} (hg : Tame (fun _ => l) g) :=
    paths_moment (f := f) hJ0 hl0 hr hd hG hGs hg (place V n) ho
  set S := sites V n
  set π := place V n
  let M (g : (V → ℝ) → ℝ) (T : Finset (Copies V n)) : ℝ := moment (fun _ => 2 * (n:ℝ)) π T g
  let P (φ : Finset (Copies V n) → ℝ) : ℝ :=
    paths (fun a a' => 2 * G (π a) (π a')) (fun a => ∑ y, G (π a) y * f y) φ S
  have hrepl {F : (V → ℝ) → ℝ} (hF : Continuous F) (hF0 : ∀ q, 0 ≤ F q) (hFB : ∀ q, F q ≤ B)
      (h : ∀ {τ : Type} (π : τ → V) (T : Finset τ), (∀ y, count π T y ≤ n) →
        moment (fun _ => 2 * (n:ℝ)) π T (fun r => |F (fun y => (count π T y : ℝ) / n) -
          F fun y => r y ^ 2| * major N l r) ≤
            δ * moment (fun _ => 2 * (n:ℝ)) π T (major N l)) (s : ℝ)
      {T : Finset (Copies V n)} (hT : T ⊆ S) :
      F (q T) * M (Z s) T ≤ M (fun r => F (sq r) * Z s r) T + c s * (δ * M (major N l) T) := by
    have hdt : Tame (fun _ => l) fun r => |F (q T) - F (sq r)| * major N l r :=
      (hm.const_mul (B + B)).of_abs_le ((continuous_const.sub (hF.comp hsq)).abs.mul hm.1)
        fun r => by
          rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (add_nonneg hB0 hB0)]
          refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
          rw [abs_of_nonneg (hF0 _), abs_of_nonneg (hF0 _)]
          exact add_le_add (hFB _) (hFB _)
    have e1 : F (q T) * M (Z s) T = M (fun r => F (q T) * Z s r) T := (moment_const_mul _ _ _).symm
    rw [e1]
    refine (moment_mono (G := fun r => F (sq r) * Z s r +
      c s * (|F (q T) - F (sq r)| * major N l r)) hd ((hZt s).const_mul _)
        ((hKZ hF hF0 hFB s).add (hdt.const_mul (c s))) (fun r => ?_) π T).trans ?_
    · have h3 : F (q T) * Z s r ≤ F (sq r) * Z s r + |F (q T) - F (sq r)| * Z s r := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (F (q T) - F (sq r))]) (hZ0 s r)
      have h4 := mul_le_mul_of_nonneg_left (hZc s r) (abs_nonneg (F (q T) - F (sq r)))
      linarith
    · rw [moment_add (hKZ hF hF0 hFB s) (hdt.const_mul (c s)) hd, moment_const_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (h π T fun y => count_le hT y) (hc s)) _
  have hterm (T : Finset (Copies V n)) (hT : T ⊆ S) :
      (K (q T) * M (Z t) T + (K (q T))⁻¹ * M (Z 0) T) / 2 ≤
        1 * M Φ T + δ * ((c t + c 0) / 2) * M (major N l) T := by
    have h3 := hrepl hK.continuous (fun q => (hK0 q).le) hB h1 t hT
    have h4 := hrepl hK'.continuous hi0 hB' h2 0 hT
    have h5 : M Φ T = (M (fun r => K (sq r) * Z t r) T + M (fun r => (K (sq r))⁻¹ * Z 0 r) T) / 2 := by
      have : Φ = fun r => 1 / 2 * (K (sq r) * Z t r + (K (sq r))⁻¹ * Z 0 r) := by
        funext r; simp only [hΦ]; ring
      simp only [M]
      rw [this, moment_const_mul, moment_add t1 t0 hd]
      ring
    rw [h5]
    linarith
  have hP := hmain.trans (paths_mono_of (S := S) hC hβ hterm)
  rw [paths_add] at hP
  have p1 := hpm (hZt t)
  have p2 := hpm hΦt
  have p3 := hpm hm
  have hgr : gram G f f ≤ (∑ x, f x) ^ 2 / (2 * (n:ℝ) - l) := gram_le hrl (hd (Classical.arbitrary V))
    hG hG0 hf
  have hgr0 : 0 ≤ gram G f f := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hf y) (hG0 y z)) (hf z)
  have q2 : 0 ≤ gram G f f * M Φ S := mul_nonneg hgr0 (moment_nonneg hΦ0 π S)
  have q3 : 0 ≤ gram G f f * M (major N l) S := mul_nonneg hgr0 (moment_nonneg (major_nonneg l) π S)
  have q1 : gram G f f * M (Z t) S ≤ (∑ x, f x) ^ 2 / (2 * (n:ℝ) - l) * M (Z t) S :=
    mul_le_mul_of_nonneg_right hgr (moment_nonneg (hZ0 t) π S)
  set w := √(M (Z 0) S / M (Z t) S) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hfinal : w * (M (opens J f (Z t)) S - (∑ x, f x) ^ 2 / (2 * (n:ℝ) - l) * M (Z t) S) ≤
      M (opens J f Φ) S + δ * ((c t + c 0) / 2) * M (opens J f (major N l)) S := by
    have r1 : w * (M (opens J f (Z t)) S - (∑ x, f x) ^ 2 / (2 * (n:ℝ) - l) * M (Z t) S) ≤
        w * (2 * P (M (Z t))) := mul_le_mul_of_nonneg_left (by linarith) hw0
    have r2 : w * (2 * P (M (Z t))) ≤ 2 * (1 * P (M Φ) + δ * ((c t + c 0) / 2) * P (M (major N l))) := by
      have : w * P (M (Z t)) ≤ 1 * P (M Φ) + δ * ((c t + c 0) / 2) * P (M (major N l)) := hP
      linarith
    have hδc : 0 ≤ δ * ((c t + c 0) / 2) := mul_nonneg hδ0.le hcc
    have r3 : δ * ((c t + c 0) / 2) * (2 * P (M (major N l))) ≤
        δ * ((c t + c 0) / 2) * M (opens J f (major N l)) S :=
      mul_le_mul_of_nonneg_left (by linarith) hδc
    linarith
  -- back to the averages
  have hMt : 0 < M (Z t) S := moment_vacuum_pos hJ hJ0 (fun y => (hrl y).trans_lt (hd y)) π S
  rcases hk.eq_or_lt with hk0 | hk0
  · simp only [hck, ← hk0, zero_mul, mul_zero, sub_zero, add_zero, le_refl]
  have hw' : √(center n (Z 0) / center n (Z t)) = w := by
    rw [hck, hck, mul_div_mul_left _ _ hk0.ne']
  rw [hw', hck, hck, hck, hck]
  have := mul_le_mul_of_nonneg_left hfinal hk
  calc _ = k * (w * (M (opens J f (Z t)) S - (∑ x, f x) ^ 2 / (2 * (n:ℝ) - l) * M (Z t) S)) := by ring
    _ ≤ _ := this
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
