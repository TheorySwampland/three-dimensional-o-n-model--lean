module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Smeared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Sum

/-!
# One good choice of the shifts

The observed sites are the lattice points in the cubes of one choice. For two
weights on opposite sides of all layers, the average over the choices bounds
the mass of the words between them which avoid the observed sites. Hence one
choice satisfies the bound in every large free region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open Finset Filter MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open Critical (Spacing)
open Stress (position)
open Current.Lattice.Unique (flip)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response response_nonneg)
open NonGaussian.Bridge.Prediction
open NonGaussian.Threshold (betaChi_pos axial axial_nonneg)

variable {t : ℝ} {N M : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing}

theorem norm_position (a : Spacing) (x : Site) : a.val * ‖x‖ ≤ ‖position a x‖ := by
  rw [mul_comm, ← le_div_iff₀ a.property]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) a.property.le)).mpr fun i => ?_
  rw [le_div_iff₀ a.property, mul_comm, Int.norm_eq_abs]
  have h := norm_le_pi_norm (position a x) i
  change ‖a.val * (x i : ℝ)‖ ≤ _ at h
  rwa [norm_mul, Real.norm_of_nonneg a.property.le, Real.norm_eq_abs] at h

theorem sites_finite (a : Spacing) (t : ℝ) (M : ℕ) (s : Choice N) :
    {x : Site | ∃ i : Label N M, ‖position a x - center t s i‖ ≤ cubeSize t N}.Finite := by
  refine (Set.finite_iUnion fun i : Label N M =>
    window_finite a (cubeSize t N + ‖center t s i‖)).subset fun x hx => ?_
  obtain ⟨i, hi⟩ := hx
  refine Set.mem_iUnion.mpr ⟨i, (norm_position a x).trans ?_⟩
  have h := norm_add_le (position a x - center t s i) (center t s i)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add hi le_rfl)

/-- The lattice sites in the cubes of one choice. -/
def sites (a : Spacing) (t : ℝ) (M : ℕ) (s : Choice N) : Finset Site :=
  (sites_finite a t M s).toFinset

theorem mem_sites {s : Choice N} {x : Site} : x ∈ sites a t M s ↔
    ∃ i : Label N M, ‖position a x - center t s i‖ ≤ cubeSize t N :=
  (sites_finite a t M s).mem_toFinset

theorem position_mirror (a : Spacing) (x : Site) :
    position a (axisReflection 0 0 x) = flip 0 (position a x) := by
  funext k
  by_cases h : k = 0
  · subst k
    simp [position, Unique.flip, axisReflection]
  · simp [position, Unique.flip, axisReflection, h]

theorem flip_norm (x y : Point 2) : ‖flip 0 x - flip 0 y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  have hk := norm_le_pi_norm (x - y) k
  by_cases h : k = 0
  · subst k
    simp only [Pi.sub_apply, Unique.flip, Function.update_self] at hk ⊢
    rwa [neg_sub_neg, norm_sub_rev]
  · simpa only [Pi.sub_apply, Unique.flip, Function.update_of_ne h] using hk

theorem sites_mirror {s : Choice N} {x : Site} (hx : x ∈ sites a t M s) :
    axisReflection 0 0 x ∈ sites a t M s := by
  obtain ⟨i, hi⟩ := mem_sites.mp hx
  refine mem_sites.mpr ⟨(!i.1, i.2), ?_⟩
  rw [position_mirror, center_flip]
  exact (flip_norm _ _).trans hi

theorem sites_near (ht : 0 < t) {s : Choice N} {x : Site} (hx : x ∈ sites a t M s) :
    a.val * |(x 0 : ℝ)| ≤ t := by
  obtain ⟨i, hi⟩ := mem_sites.mp hx
  have h₁ := center_near ht s i
  have hr := cubeSize_pos ht i.2.1.pos
  have h₂ := ((Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm (position a x - center t s i) 0)).trans hi
  have h₃ : |position a x 0| = a.val * |(x 0 : ℝ)| := by
    change |a.val * (x 0 : ℝ)| = _
    rw [abs_mul, abs_of_pos a.property]
  rw [← h₃]
  have h₄ := abs_sub_abs_le_abs_sub (position a x 0) (center t s i 0)
  rw [Pi.sub_apply] at h₂
  linarith only [h₁, h₂, h₄, hr]

/-- A word through all layers inside the box meets the cubes of every choice
that takes one of the marked shifts. -/
theorem word_hit (ht : 0 < t) (ha : a.val ≤ cubeSize t N) {R : ℕ}
    (hR : a.val * R ≤ 10 * cubeSize t N * M) {Λ : Finset Site} {x y : ↥Λ}
    (hx : t ≤ a.val * (x.val 0 : ℝ)) (hy : (y.val 0 : ℝ) ≤ 0) {w : List ↥Λ}
    (hw : NonGaussian.Bridge.ordinary (freeGraph betaChi_pos.le Λ) 1 x y w ≠ 0)
    (hb : ∀ u ∈ w, u.val ∈ box R) :
    ∃ c : Choice N, ∀ s, (∃ j, s j = c j) → ∃ u ∈ w, u.val ∈ sites a t M s := by
  have h (j : Fin N) : ∃ d : Fin 10 × Fin 10, ∀ s : Choice N, s j = d →
      ∃ u ∈ w, u.val ∈ sites a t M s := by
    have hh := height_bounds ht j
    have hr := cubeSize_pos ht j.pos
    have ha₀ : 0 < a.val := a.property
    let l := ⌊height t N j / a.val⌋
    have h₁ : (l : ℝ) * a.val ≤ height t N j := (le_div_iff₀ ha₀).mp (Int.floor_le _)
    have h₂ : height t N j < (l + 1) * a.val := (div_lt_iff₀ ha₀).mp (Int.lt_floor_add_one _)
    have hl : l < x.val 0 := by
      have : (l : ℝ) * a.val < (x.val 0 : ℝ) * a.val := by linarith only [h₁, hh.2, hr, hx, ht]
      exact_mod_cast (mul_lt_mul_iff_left₀ ha₀).mp this
    have hl' : y.val 0 ≤ l := by
      have h₀ : (0 : ℤ) ≤ l := Int.floor_nonneg.mpr
        (div_nonneg ((by positivity : 0 ≤ t / 3).trans hh.1) ha₀.le)
      have : y.val 0 ≤ 0 := by exact_mod_cast hy
      omega
    obtain ⟨u, hu, he⟩ := word_level hw hl hl'
    have hc (k : Fin 3) : |position a u.val k| ≤ 10 * cubeSize t N * M := by
      have hk := (Pressure.box_mem_iff _ _).mp (hb u hu) k
      have hk' : |((u.val k : ℤ) : ℝ)| ≤ R := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      change |a.val * ((u.val k : ℤ) : ℝ)| ≤ _
      rw [abs_mul, abs_of_pos ha₀]
      exact (mul_le_mul_of_nonneg_left hk' ha₀.le).trans hR
    have h₀ : |position a u.val 0 - height t N j| ≤ cubeSize t N := by
      change |a.val * ((u.val 0 : ℤ) : ℝ) - height t N j| ≤ _
      rw [he, abs_le]
      constructor <;> linarith only [h₁, h₂, ha, hr]
    obtain ⟨d, hd⟩ := center_hit ht j h₀ (hc 1) (hc 2)
    exact ⟨d, fun s hs => ⟨u, hu, mem_sites.mpr (hd s hs)⟩⟩
  choose c hc using h
  exact ⟨c, fun s ⟨j, hj⟩ => hc j s hj⟩

/-- Item C3: one choice of the shifts for weights on opposite sides. -/
theorem exists_choice (hν : IsFreeBoundaryState betaChi ν) (ht : 0 < t)
    (ha : a.val ≤ cubeSize t N) {r R : ℕ} (hr : 2 * r ≤ R)
    (hR : a.val * R ≤ 10 * cubeSize t N * M) {p q : Site → Fin 2 → ℝ}
    (hp : ∀ x c, p x c ≠ 0 → x ∈ box r ∧ t ≤ a.val * (x 0 : ℝ))
    (hq : ∀ x c, q x c ≠ 0 → x ∈ box r ∧ (x 0 : ℝ) ≤ 0) :
    ∀ᶠ Λ : Finset Site in atTop, ∃ s : Choice N,
      crossing (freeGraph betaChi_pos.le Λ) (observedSites Λ (sites a t M s))
          (fun x => p x.val) (fun x => q x.val) ≤
        (99 / 100 : ℝ) ^ N * (∑ x : ↥Λ, ∑ y : ↥Λ, size (fun x : ↥Λ => p x.val) x *
          size (fun x : ↥Λ => q x.val) y * response (freeGraph betaChi_pos.le Λ) 1 x y) +
        12 * axial ν R * ((∑ x : ↥Λ, size (fun x : ↥Λ => p x.val) x) *
          ∑ x : ↥Λ, size (fun x : ↥Λ => q x.val) x) := by
  have he := (eventually_all_finset (box r)).mpr fun x hx =>
    (eventually_all_finset (box r)).mpr fun y hy => eventually_all.mpr fun e : Side =>
      eventually_face (o := 0) (x := x) (y := y) hν (by rwa [sub_zero]) (by rwa [sub_zero]) hr e
  filter_upwards [he] with Λ hΛ
  let g := freeGraph betaChi_pos.le Λ
  let P := size (fun x : ↥Λ => p x.val)
  let Q := size (fun x : ↥Λ => q x.val)
  let Z (s : Choice N) := observedSites Λ (sites a t M s)
  have hP (x : ↥Λ) : 0 ≤ P x := size_nonneg _ x
  have hQ (x : ↥Λ) : 0 ≤ Q x := size_nonneg _ x
  have hax := axial_nonneg hν R
  have hne {f : ↥Λ → Fin 2 → ℝ} {x : ↥Λ} (h : size f x ≠ 0) : ∃ c, f x c ≠ 0 := by
    by_contra! hn
    exact h (sum_eq_zero fun c _ => by rw [hn c, abs_zero])
  have hs (x y : ↥Λ) (hx : P x ≠ 0) (hy : Q y ≠ 0) :
      (∑ s : Choice N, (misses g (Z s) x y).toReal) ≤
        (99 : ℝ) ^ N * response g 1 x y + (100 : ℝ) ^ N * (12 * axial ν R) := by
    obtain ⟨c, hc⟩ := hne hx
    obtain ⟨d, hd⟩ := hne hy
    obtain ⟨hx₁, hx₂⟩ := hp _ c hc
    obtain ⟨hy₁, hy₂⟩ := hq _ d hd
    have hxR : x.val ∈ box R := by
      rw [Pressure.box_mem_iff] at hx₁ ⊢
      exact fun i => by have := hx₁ i; omega
    have hm := shift_sum (Λ := Λ) (a := x) (b := y) (fun s : Choice N => sites a t M s) hxR
      fun w hw hb => word_hit ht ha hR hx₂ hy₂ hw hb
    have hf : (∑ e : Side, through g (observedSites Λ (face 0 R e)) x y) ≤
        ENNReal.ofReal (12 * axial ν R) := by
      refine (sum_le_sum fun e _ => hΛ _ hx₁ _ hy₁ e x y rfl rfl).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg zero_le_two hax]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sum_const, card_univ, show Fintype.card Side = 6 by decide, nsmul_eq_mul]
      norm_num
      linarith
    have hc₁ : Fintype.card (Fin 10 × Fin 10) = 100 := by simp
    rw [hc₁] at hm
    have h₀ := response_nonneg g 1 x y
    have hm' : (∑ s : Choice N, misses g (Z s) x y) ≤
        ENNReal.ofReal ((99 : ℝ) ^ N * response g 1 x y + (100 : ℝ) ^ N * (12 * axial ν R)) := by
      refine hm.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      refine add_le_add (mul_le_mul' (le_of_eq ?_) le_rfl) (mul_le_mul' (le_of_eq ?_) hf)
      · rw [← ENNReal.ofReal_natCast]
        norm_num
      · rw [← ENNReal.ofReal_natCast]
        norm_num
    rw [← ENNReal.toReal_sum fun s _ => (finite g (Z s) x y).2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let B := (99 / 100 : ℝ) ^ N * (∑ x, ∑ y, P x * Q y * response g 1 x y) +
    12 * axial ν R * ((∑ x, P x) * ∑ x, Q x)
  have hsum : (∑ s : Choice N, crossing g (Z s) (fun x => p x.val) (fun x => q x.val)) ≤
      ∑ _s : Choice N, B := by
    unfold crossing
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset (Choice N))) (t := (univ : Finset ↥Λ))]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have hc₁ : Fintype.card (Fin 10 × Fin 10) = 100 := by simp
    rw [hc₁]
    have hB : ((100 ^ N : ℕ) : ℝ) * B = ∑ x, ∑ y, P x * Q y *
        ((99 : ℝ) ^ N * response g 1 x y + (100 : ℝ) ^ N * (12 * axial ν R)) := by
      have h₁ : ((100 ^ N : ℕ) : ℝ) * (99 / 100 : ℝ) ^ N = 99 ^ N := by
        rw [Nat.cast_pow, ← mul_pow]
        norm_num
      simp only [B, mul_add, sum_add_distrib]
      rw [← mul_assoc, h₁, sum_mul_sum]
      simp only [mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)
        (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by push_cast; ring)
    rw [hB]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    by_cases hx : P x = 0
    · change P x * Q y * _ ≤ _
      rw [hx, zero_mul, zero_mul, zero_mul]
    by_cases hy : Q y = 0
    · change P x * Q y * _ ≤ _
      rw [hy, mul_zero, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hs x y hx hy) (mul_nonneg (hP x) (hQ y))
  obtain ⟨s, _, h⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨s, h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
