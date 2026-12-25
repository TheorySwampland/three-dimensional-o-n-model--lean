module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Core

/-! The second moment of the reading in the field, plateau/tilted.md (1), by the exact
formula for two sites and the expansion of the core with positive coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}

variable (hN : 2 ≤ N.val) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {i j k : Fin N}
  (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (S B : Finset I) {f : I → ℝ} (hf : ∀ x, 0 ≤ f x)
  (t : ℝ)

omit [Fintype E] in
theorem lin_tilt (hik : i ≠ k) (a : ℝ) (σ : I → Spin N) :
    lin (within S f) (tilt i k a t) (fun x => (σ x).val) = source i k S f a t σ := by
  have h (x : I) : ∑ c, (within S f x : ℂ) * tilt i k a t c * ((σ x).val c : ℂ) =
      if x ∈ S then (f x : ℂ) * ((√2 : ℂ) * a * ((σ x).val i : ℂ) +
        (√2 : ℂ) * slope a t * ((σ x).val k : ℂ)) else 0 := by
    have h1 (c : Fin N) : (within S f x : ℂ) * tilt i k a t c * ((σ x).val c : ℂ) =
        (within S f x : ℂ) * ((if c = i then (√2 : ℂ) * a * ((σ x).val i : ℂ) else 0) +
          if c = k then (√2 : ℂ) * slope a t * ((σ x).val k : ℂ) else 0) := by
      by_cases hi : c = i
      · subst hi; simp [tilt, hik]; ring
      · by_cases hk : c = k
        · subst hk; simp [tilt, hi]; ring
        · simp [tilt, hi, hk]
    rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq' , Finset.sum_ite_eq', within]
    split_ifs <;> simp_all
  rw [lin, Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, source, part, part, Complex.ofReal_sum, Complex.ofReal_sum, mul_add,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by push_cast; ring

include hN in
theorem load_nonneg : IsNonneg (load hN u v hJ S t i f) := fun q hq => by
  rw [weight_field hN (graph u v J hJ) i S f t hq]
  exact ⟨Slot.weight_real _ i S f t q hq.1, Complex.ofReal_im _⟩

/-- The masses of tilted.md. -/
def bond (r : ℕ) (x y : I) : ℝ :=
  (cross (graph u v J hJ) (within S f) (load hN u v hJ S t i f) x y r).re

include hf in
theorem bond_spec (r : ℕ) (x y : I) : 0 ≤ bond hN u v hJ (i := i) S (f := f) t r x y ∧
    cross (graph u v J hJ) (within S f) (load hN u v hJ S t i f) x y r =
      (bond hN u v hJ (i := i) S (f := f) t r x y : ℂ) := by
  have hF (x : I) : 0 ≤ within S f x := by rw [within]; split_ifs; exacts [hf x, le_rfl]
  have hp (x y : I) : 0 ≤ pt x y := by
    rw [pt]; exact (Pi.single_nonneg.mpr zero_le_one : (0 : I → ℝ) ≤ Pi.single x 1) y
  have h := (((positive_link (g := graph u v J hJ) (hp x) (hp y)).pow (4 - r)).mul
    ((positive_link (hp x) hF).pow r)).mul ((positive_link (hp y) hF).pow r) |>.mass
      (load_nonneg hN u v hJ (i := i) S (f := f) t)
  exact ⟨h.1, Complex.ext rfl h.2⟩

include hij hik hjk hf in
/-- The core as a combination of the masses. -/
theorem core_eq {a : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (x y : I) :
    core (gibbs (N := N) (exchange u v J)) i j k S f 4 a t x y *
        weight (graph u v J hJ) i S f t 1 =
      24 * bond hN u v hJ (i := i) S (f := f) t 0 x y +
        48 * a ^ 2 * bond hN u v hJ (i := i) S (f := f) t 1 x y +
        18 * a ^ 4 * bond hN u v hJ (i := i) S (f := f) t 2 x y +
        2 * a ^ 6 * bond hN u v hJ (i := i) S (f := f) t 3 x y +
        a ^ 8 / 16 * bond hN u v hJ (i := i) S (f := f) t 4 x y := by
  let g := graph u v J hJ
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hw := (weight_one_pos g i S f t).ne'
  have h := corr_ratio hN u v hJ (i := i) S (f := f) t
    (mono (pt x) (pt y) (within S f) (ray i j) (bar i j) (tilt i k a t) 4 4)
  have e1 : (fun σ : I → Spin N => mono (pt x) (pt y) (within S f) (ray i j) (bar i j)
      (tilt i k a t) 4 4 fun z => (σ z).val) = fun σ => coord i j (σ x) ^ 4 *
        conj (coord i j (σ y)) ^ 4 * Complex.exp (source i k S f a t σ) := by
    funext σ
    rw [mono, lin_ray, lin_bar, sum_pt, sum_pt, lin_tilt S t hik]
  have d1 : 1 / 2 * dot (ray i j) (tilt i k a t) = (√2 : ℂ) * a / 2 := by
    rw [ray, tilt, dot_three hij hik hjk]; ring
  have d2 : 1 / 2 * dot (bar i j) (tilt i k a t) = (√2 : ℂ) * a / 2 := by
    rw [bar, tilt, dot_three hij hik hjk]; ring
  have e2 := congrArg (fun F : Table I => F.val 1)
    (state_moments hN g (within S f) hij d1 d2 x y 4 4)
  rw [state, tab_apply _ inside_one, field_congr g (within S f) hN (dot_tilt hik ha.le ht)] at e2
  have p2 : ((√2 : ℂ) * a / 2) ^ 2 = ((a ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (a : ℂ) ^ 2 / 4 * h2
  have p4 : ((√2 : ℂ) * a / 2) ^ 4 = ((a ^ 4 / 4 : ℝ) : ℂ) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, p2]; push_cast; ring
  have p6 : ((√2 : ℂ) * a / 2) ^ 6 = ((a ^ 6 / 8 : ℝ) : ℂ) := by
    rw [show ((√2 : ℂ) * a / 2) ^ 6 = (((√2 : ℂ) * a / 2) ^ 2) ^ 3 by ring, p2]; push_cast; ring
  have p8 : ((√2 : ℂ) * a / 2) ^ 8 = ((a ^ 8 / 16 : ℝ) : ℂ) := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, p2]; push_cast; ring
  have e3 : mass (load hN u v hJ S t i f)
      (moments g (within S f) ((√2 : ℂ) * a / 2) x y 4 4) =
      ((24 * bond hN u v hJ (i := i) S (f := f) t 0 x y +
        48 * a ^ 2 * bond hN u v hJ (i := i) S (f := f) t 1 x y +
        18 * a ^ 4 * bond hN u v hJ (i := i) S (f := f) t 2 x y +
        2 * a ^ 6 * bond hN u v hJ (i := i) S (f := f) t 3 x y +
        a ^ 8 / 16 * bond hN u v hJ (i := i) S (f := f) t 4 x y : ℝ) : ℂ) := by
    have hb (r : ℕ) := (bond_spec hN u v hJ (i := i) S hf t r x y).2
    push_cast
    rw [← hb 0, ← hb 1, ← hb 2, ← hb 3, ← hb 4, moments_four, p2, p4, p6, p8]
    simp only [map_add, map_smul, smul_eq_mul, cross, Nat.sub_zero, pow_zero, mul_one, one_mul,
      Nat.reduceSub]
    push_cast
    ring
  rw [e1] at h
  rw [core, h, e2, div_mul_cancel₀ _ hw]
  exact (congrArg Complex.re e3).trans (Complex.ofReal_re _)

include hN hf in
/-- The second moment of the reading by masses of chains. -/
theorem reading_square : ∫ q, reading N B q ^ 2 * ratio (graph u v J hJ) i S f t q
      ∂bridge (graph u v J hJ) i S f =
    ∑ x ∈ B, ∑ y ∈ B, (2 * half N * (half N + 1) * bond hN u v hJ (i := i) S (f := f) t 1 x y +
      (2 - half N) * t ^ 2 * bond hN u v hJ (i := i) S (f := f) t 2 x y +
      t ^ 4 / 2 * bond hN u v hJ (i := i) S (f := f) t 3 x y) /
        weight (graph u v J hJ) i S f t 1 := by
  obtain ⟨K, hK⟩ := reading_bound (I := I) N B
  have h := congrArg Complex.re (bridge_mass hN (graph u v J hJ) i S hf t
    (ψ := fun q => reading N B q ^ 2)
    ((continuous_reading N B).measurable.pow_const 2) (K := K ^ 2)
    (fun q hq => by simp only [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK q hq) 2)
    (∑ x ∈ B, ∑ y ∈ B, center N x (center N y (load hN u v hJ S t i f))) fun q hq => by
      have e (F : Table I) : (∑ y ∈ B, center N y F).val q = (reading N B q : ℂ) * F.val q :=
        readTable_val B F hq
      have e' : (∑ x ∈ B, ∑ y ∈ B, center N x (center N y (load hN u v hJ S t i f))).val q =
          ∑ x ∈ B, ∑ y ∈ B, (centered N (1 - q x) : ℂ) *
            (center N y (load hN u v hJ S t i f)).val q := by
        simp only [← center_val _ _ hq]
        simp
      rw [e', reading, Complex.ofReal_pow, Complex.ofReal_sum, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => center_val y _ hq))
  rw [Complex.ofReal_re, Complex.div_ofReal_re] at h
  rw [h, mass_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mass_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => congrArg (· / _) ?_
  have h1 := (load_weight hN u v hJ (i := i) S (f := f) t).second x y
  have hb (r : ℕ) := (bond_spec hN u v hJ (i := i) S hf t r x y).2
  rw [hb 1, hb 2, hb 3] at h1
  have h3 : mass (center N x (center N y (load hN u v hJ S t i f)))
      (link (graph u v J hJ) (within S f) (within S f)) =
      ((2 * half N * (half N + 1) * bond hN u v hJ (i := i) S (f := f) t 1 x y +
      (2 - half N) * t ^ 2 * bond hN u v hJ (i := i) S (f := f) t 2 x y +
      t ^ 4 / 2 * bond hN u v hJ (i := i) S (f := f) t 3 x y : ℝ) : ℂ) := by
    simp only [center, map_sub, map_smul, mass_sub]
    push_cast at h1 ⊢
    linear_combination h1
  rw [h3, Complex.ofReal_re]

/-- The constant of the second moment. -/
def width (N : ℕ+) : ℝ := 2 * half N * (half N + 1) + |2 - half N| + 1

theorem half_nonneg (N : ℕ+) : 0 ≤ half N := by unfold half; positivity

theorem width_nonneg (N : ℕ+) : 0 ≤ width N := by
  have := half_nonneg N
  unfold width; positivity

include hN hij hik hjk hf in
/-- The second moment of the reading is bounded by the core at any amplitudes. -/
theorem reading_core (ht : 0 ≤ t) (a : Fin 3 → I → I → ℝ) (ha : ∀ r x y, 0 < a r x y) :
    ∫ q, reading N B q ^ 2 * ratio (graph u v J hJ) i S f t q ∂bridge (graph u v J hJ) i S f ≤
      width N * ∑ x ∈ B, ∑ y ∈ B,
        (core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 0 x y) t x y / a 0 x y ^ 2 +
          t ^ 2 * core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 1 x y) t x y /
            a 1 x y ^ 4 +
          t ^ 4 * core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 2 x y) t x y /
            a 2 x y ^ 6) := by
  rw [reading_square hN u v hJ S B hf t, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hw := weight_one_pos (graph u v J hJ) i S f t
  have hb (r : ℕ) := (bond_spec hN u v hJ (i := i) S hf t r x y).1
  have hc (r : Fin 3) := core_eq hN u v hJ hij hik hjk S hf t (ha r x y) ht x y
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  have b3 := hb 3
  have b4 := hb 4
  set w := weight (graph u v J hJ) i S f t 1
  set m0 := bond hN u v hJ (i := i) S (f := f) t 0 x y
  set m1 := bond hN u v hJ (i := i) S (f := f) t 1 x y
  set m2 := bond hN u v hJ (i := i) S (f := f) t 2 x y
  set m3 := bond hN u v hJ (i := i) S (f := f) t 3 x y
  set m4 := bond hN u v hJ (i := i) S (f := f) t 4 x y
  have c1 : m1 / w ≤ core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 0 x y) t x y /
      a 0 x y ^ 2 := by
    have hp := ha 0 x y
    rw [div_le_div_iff₀ hw (by positivity), hc 0]
    have : 0 ≤ 24 * m0 + 47 * a 0 x y ^ 2 * m1 + 18 * a 0 x y ^ 4 * m2 + 2 * a 0 x y ^ 6 * m3 +
      a 0 x y ^ 8 / 16 * m4 := by positivity
    linarith
  have c2 : m2 / w ≤ core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 1 x y) t x y /
      a 1 x y ^ 4 := by
    have hp := ha 1 x y
    rw [div_le_div_iff₀ hw (by positivity), hc 1]
    have : 0 ≤ 24 * m0 + 48 * a 1 x y ^ 2 * m1 + 17 * a 1 x y ^ 4 * m2 + 2 * a 1 x y ^ 6 * m3 +
      a 1 x y ^ 8 / 16 * m4 := by positivity
    linarith
  have c3 : m3 / w ≤ core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 2 x y) t x y /
      a 2 x y ^ 6 := by
    have hp := ha 2 x y
    rw [div_le_div_iff₀ hw (by positivity), hc 2]
    have : 0 ≤ 24 * m0 + 48 * a 2 x y ^ 2 * m1 + 18 * a 2 x y ^ 4 * m2 + 1 * a 2 x y ^ 6 * m3 +
      a 2 x y ^ 8 / 16 * m4 := by positivity
    linarith
  have hk := half_nonneg N
  have n1 : 0 ≤ m1 / w := by positivity
  have n2 : 0 ≤ t ^ 2 * (m2 / w) := by positivity
  have n3 : 0 ≤ t ^ 4 * (m3 / w) := by positivity
  have k1 : 2 * half N * (half N + 1) ≤ width N := by
    unfold width; linarith [abs_nonneg (2 - half N)]
  have k2 : 2 - half N ≤ width N := by
    unfold width; linarith [le_abs_self (2 - half N), mul_nonneg (mul_nonneg zero_le_two hk)
      (add_nonneg hk zero_le_one)]
  have k3 : 1 / 2 ≤ width N := by
    unfold width; linarith [abs_nonneg (2 - half N), mul_nonneg (mul_nonneg zero_le_two hk)
      (add_nonneg hk zero_le_one)]
  calc _ = 2 * half N * (half N + 1) * (m1 / w) + (2 - half N) * (t ^ 2 * (m2 / w)) +
        1 / 2 * (t ^ 4 * (m3 / w)) := by ring
    _ ≤ width N * (m1 / w) + width N * (t ^ 2 * (m2 / w)) + width N * (t ^ 4 * (m3 / w)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right k1 n1)
        (mul_le_mul_of_nonneg_right k2 n2)) (mul_le_mul_of_nonneg_right k3 n3)
    _ = width N * (m1 / w + t ^ 2 * (m2 / w) + t ^ 4 * (m3 / w)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (width_nonneg N)
      rw [mul_div_assoc, mul_div_assoc]
      exact add_le_add (add_le_add c1 (mul_le_mul_of_nonneg_left c2 (by positivity)))
        (mul_le_mul_of_nonneg_left c3 (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
