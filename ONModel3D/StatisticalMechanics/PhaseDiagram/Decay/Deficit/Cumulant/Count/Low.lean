module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Block

/-! The second and the third cumulant as matrices, divided by the dyadic diameters, corollary 4 of
research/phase-diagram/work/deficit-merge.md. Every part has blocks whose square sums are known
from the counting, so that its largest singular value and its square sum are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory

/-- The size of one part at the scale `R / q`, relative to the constants. -/
def partSize (ρ w u v v' : ℝ) (r : ℕ) (q : ℝ) : ℝ :=
  w ^ v * u ^ v' * q ^ ((ρ - 3/2) * r + v + v')

theorem share_le {R b ρ w u θ v v' q : ℝ} {d : ℕ} (hR : 0 < R) (hb : 0 < b) (hw : 0 < w) (hu : 0 < u)
    (hv : 0 ≤ v) (hv1 : 2 * v ≤ θ) (hv' : 0 ≤ v') (hv1' : 2 * v' ≤ 1/20000) (hq : 1 ≤ q) :
    (b * (R / (R / q)) ^ ρ) ^ (2 * d) *
      (min 1 (w * R / (R / q)) ^ θ * min 1 (u * R / (R / q)) ^ (1/20000 : ℝ)) * (R / q) ^ (3 * d) ≤
        (R ^ 3 * b ^ 2) ^ d * partSize ρ w u v v' d q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have e1 : R / (R / q) = q := by field_simp
  have e2 (z : ℝ) : z * R / (R / q) = z * q := by field_simp
  rw [e1, e2, e2]
  have h1 (z p p' : ℝ) (hz : 0 < z) (hp : 0 ≤ p') (hpp : p' ≤ p) :
      min 1 (z * q) ^ p ≤ z ^ p' * q ^ p' := by
    rw [← Real.mul_rpow hz.le hq0.le]
    have h2 : 0 < min 1 (z * q) := lt_min one_pos (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_ge h2 (min_le_left _ _) hpp).trans
      (Real.rpow_le_rpow h2.le (min_le_right _ _) hp)
  have h3 := h1 w θ (2 * v) hw (by positivity) hv1
  have h4 := h1 u (1/20000) (2 * v') hu (by positivity) hv1'
  have h5 : 0 ≤ min 1 (u * q) ^ (1/20000 : ℝ) := Real.rpow_nonneg (by positivity) _
  have e3 : partSize ρ w u v v' d q ^ 2 = w ^ (2 * v) * u ^ (2 * v') *
      (((q ^ ρ) ^ (2 * d) * q ^ (2 * v) * q ^ (2 * v')) / q ^ (3 * d)) := by
    have e4 : (q ^ ((ρ - 3/2) * d + v + v')) ^ 2 =
        ((q ^ ρ) ^ (2 * d) * q ^ (2 * v) * q ^ (2 * v')) / q ^ (3 * d) := by
      rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast (q ^ ρ),
        ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q (3 * d), ← Real.rpow_add hq0,
        ← Real.rpow_add hq0, ← Real.rpow_sub hq0]
      congr 1; push_cast; ring
    have e5 (z p : ℝ) (hz : 0 < z) : (z ^ p) ^ 2 = z ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; congr 1; push_cast; ring
    rw [partSize, mul_pow, mul_pow, e4, e5 w v hw, e5 u v' hu]
  rw [e3]
  calc _ ≤ (b * q ^ ρ) ^ (2 * d) * ((w ^ (2 * v) * q ^ (2 * v)) * (u ^ (2 * v') * q ^ (2 * v'))) *
        (R / q) ^ (3 * d) := by gcongr
    _ = _ := by rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; field_simp

theorem geometric_small : ∃ G : ℝ, 1 ≤ G ∧ ∀ (K : ℕ) (γ : ℝ), γ ≤ -(1/20) →
    ∑ k ∈ range K, ((2:ℝ) ^ k) ^ γ ≤ G := by
  set s := (2:ℝ) ^ (-(1/20) : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ⟨(1 - s)⁻¹, (one_le_inv₀ (by linarith)).2 (by linarith), fun K γ hγ => ?_⟩
  have h (k : ℕ) : ((2:ℝ) ^ k) ^ γ ≤ s ^ k := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (0:ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [geom_sum_eq hs1.ne, ← one_div, div_le_iff_of_neg (by linarith)]
  have : 0 < s ^ K := by positivity
  have h1 : 1 / (1 - s) * (s - 1) = -1 := by
    rw [one_div, inv_mul_eq_div, div_eq_iff (by linarith)]; ring
  rw [h1]; linarith

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- All slots of a table from one slot and the other ones. -/
def glue {V : Type} {r : ℕ} (a : Fin r) (v : V) (y : {l // l ≠ a} → V) (l : Fin r) : V :=
  if h : l = a then v else y ⟨l, h⟩

theorem glue_self {V : Type} {r : ℕ} (a : Fin r) (v : V) (y : {l // l ≠ a} → V) :
    glue a v y a = v := dite_eq_left rfl

theorem glue_other {V : Type} {r : ℕ} (a : Fin r) (v : V) (y : {l // l ≠ a} → V) (l : {l // l ≠ a}) :
    glue a v y l = y l := dite_eq_right l.2

/-- The table with one slot in an interval, as a matrix. -/
def low (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (w : ℝ) {r : ℕ}
    (a b : Fin r) (t : ℤ) (u : ℝ) : Matrix ↥(slab 1 w R) ({l // l ≠ a} → ↥(slab 1 w R)) ℝ :=
  unfold a (Tensor.restrict b (band (slab 1 w R) t u R) fun x => |zero i j ν R (slab 1 w R) x|)

/-- The part of one dyadic diameter. -/
def lowPart (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (w : ℝ) {r : ℕ}
    (a b : Fin r) (t : ℤ) (u : ℝ) (k : ℕ) :
    Matrix ↥(slab 1 w R) ({l // l ≠ a} → ↥(slab 1 w R)) ℝ :=
  Matrix.of fun v y => if level R (fun l => (glue a v y l).val) = k then low i j ν R w a b t u v y else 0

theorem low_eq_sum (R : ℕ) (w : ℝ) {r : ℕ} (a b : Fin r) (t : ℤ) (u : ℝ) : low i j ν R w a b t u =
    ∑ k ∈ range (Nat.log 2 R + 1), lowPart i j ν R w a b t u k := by
  ext v y
  rw [Matrix.sum_apply]
  simp only [lowPart, Matrix.of_apply]
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (level_le R _)))]

open scoped Classical in
/-- The square of an entry. -/
theorem low_sq (R : ℕ) (w : ℝ) (hY : 0 < unit i j ν R) {r : ℕ} (a b : Fin r) (t : ℤ) (u : ℝ) (k : ℕ)
    (v : ↥(slab 1 w R)) (y : {l // l ≠ a} → ↥(slab 1 w R)) :
    lowPart i j ν R w a b t u k v y ^ 2 ≤
      if level R (fun l => (glue a v y l).val) = k ∧ glue a v y b ∈ band (slab 1 w R) t u R then
        kernel i j ν (fun l => (glue a v y l).val) ^ 2 / unit i j ν R ^ r else 0 := by
  have e : low i j ν R w a b t u v y = if glue a v y b ∈ band (slab 1 w R) t u R then
      |zero i j ν R (slab 1 w R) (glue a v y)| else 0 := by
    have e0 : low i j ν R w a b t u v y = Tensor.restrict b (band (slab 1 w R) t u R)
      (fun x => |zero i j ν R (slab 1 w R) x|) (glue a v y) := rfl
    rw [e0, Tensor.restrict]
  simp only [lowPart, Matrix.of_apply, e]
  by_cases h1 : level R (fun l => (glue a v y l).val) = k
  · by_cases h2 : glue a v y b ∈ band (slab 1 w R) t u R
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, sq_abs, zero_eq, div_pow, ← pow_mul,
        mul_comm r 2, pow_mul, Real.sq_sqrt hY.le]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h => h2 h.2]; simp
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]; simp

/-- The largest singular value and the square sum of one part. -/
theorem low_part (h : Setting β ν i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R → ∀ w u : ℝ, 1 / R ≤ w →
      1 / R ≤ u → ∀ (t : ℤ) (r : ℕ), 2 ≤ r → r ≤ 3 → ∀ (a b : Fin r) (v v' : ℝ), 0 ≤ v →
        v ≤ 29/60 * r → 0 ≤ v' → v' ≤ 1/40000 → ∀ k ≤ Nat.log 2 R,
          Schatten.top (lowPart i j ν R w a b t u k) ≤ 12 * (C * partSize ρ w u v v' r (2 ^ k)) ∧
            ∑ x, ∑ y, lowPart i j ν R w a b t u k x y ^ 2 ≤
              27 * (2 ^ k) ^ 3 * (C * partSize ρ w u v v' r (2 ^ k)) ^ 2 := by
  classical
  obtain ⟨n₀, C, hn₀, hC, hcl⟩ := cell_sum h hρ0 hρ C₀
  set n := max n₀ 3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn₀.trans (le_max_left _ _)
  have hCn : 1 ≤ C * n := by nlinarith
  refine ⟨(C * n) ^ (1503 * 3), one_le_pow₀ hCn, ?_⟩
  intro R hR hrec w u hw hu t r hr2 hr3 a b v v' hv hv1 hv' hv1' k hk
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  have hY : 0 < unit i j ν R := by unfold unit; positivity
  have hq : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  set σ := (C * n) ^ (1503 * 3) * partSize ρ w u v v' r (2 ^ k) with hσ
  have hσ0 : 0 ≤ σ := by unfold partSize at hσ; rw [hσ]; positivity
  set M := lowPart i j ν R w a b t u k
  let S := slab 1 w R
  let ψ (p : ↥S × ({l // l ≠ a} → ↥S)) (l : Fin r) : Site := (glue a p.1 p.2 l).val
  have hψ : Function.Injective ψ := fun p p' e => by
    have e1 (l) : glue a p.1 p.2 l = glue a p'.1 p'.2 l := Subtype.ext (congrFun e l)
    refine Prod.ext ?_ (funext fun l => ?_)
    · have := e1 a; rwa [glue_self, glue_self] at this
    · have := e1 l; rwa [glue_other, glue_other] at this
  have hblock (g : Site) : ∑ x with cell R k x.val = g, ∑ y, M x y ^ 2 ≤ σ ^ 2 := by
    let P : Finset (↥S × ({l // l ≠ a} → ↥S)) := univ.filter fun p =>
      cell R k p.1.val = g ∧ level R (ψ p) = k ∧ glue a p.1 p.2 b ∈ band S t u R
    have h1 : ∑ x with cell R k x.val = g, ∑ y, M x y ^ 2 ≤
        (∑ x ∈ P.image ψ, kernel i j ν x ^ 2) / unit i j ν R ^ r := by
      have e2 : ∑ p ∈ P, kernel i j ν (ψ p) ^ 2 / unit i j ν R ^ r = ∑ x, ∑ y,
          if cell R k x.val = g ∧ level R (ψ (x, y)) = k ∧ glue a x y b ∈ band S t u R then
            kernel i j ν (ψ (x, y)) ^ 2 / unit i j ν R ^ r else 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
      rw [sum_image fun p _ p' _ e => hψ e, sum_div, e2, sum_filter]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : cell R k x.val = g
      · rw [ite_eq_left hx]
        refine sum_le_sum fun y _ => (low_sq R w hY a b t u k x y).trans (le_of_eq ?_)
        simp only [hx, true_and]
        rfl
      · rw [ite_eq_right hx]
        exact sum_nonneg fun y _ => by split_ifs <;> positivity
    have h2 := hcl n (le_max_left _ _) R hR hrec (Fin r) (by simpa using hr2)
      (by rw [Fintype.card_fin]; exact hr3.trans (le_max_right _ _)) ∅ b a t w u hw hu k g (P.image ψ)
      (fun x hx l => by
        obtain ⟨p, -, rfl⟩ := mem_image.1 hx
        exact (mem_slab (glue a p.1 p.2 l).2).1)
      (fun x hx l _ => by
        obtain ⟨p, -, rfl⟩ := mem_image.1 hx
        exact (mem_slab (glue a p.1 p.2 l).2).2)
      (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have h3 := (mem_filter.1 hp).2.2.2
        exact ⟨by exact_mod_cast h3.1, h3.2⟩)
      (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have h3 := (mem_filter.1 hp).2
        refine ⟨h3.2.1, ?_⟩
        change cell R k (glue a p.1 p.2 a).val = g
        rw [glue_self]; exact h3.1) hk
    rw [Fintype.card_fin] at h2
    have hθ : thin (Fin r) ∅ = 29/30 * r := by
      unfold thin; rw [ite_eq_left ⟨by simpa using hr3, rfl⟩, Fintype.card_fin]
    have h3 := share_le (d := r) (ρ := ρ) (θ := thin (Fin r) ∅) hR0 hb hw0 hu0 hv
      (by rw [hθ]; linarith) hv' (by linarith) hq
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    calc _ ≤ (C * n) ^ (3006 * 3) * (unit i j ν R ^ r * partSize ρ w u v v' r (2 ^ k) ^ 2) := by
          refine mul_le_mul (pow_le_pow_right₀ hCn (Nat.mul_le_mul_left _ hr3)) h3 ?_ (by positivity)
          have a1 : 0 ≤ min 1 (w * R / (R / 2 ^ k)) ^ thin (Fin r) ∅ :=
            Real.rpow_nonneg (by positivity) _
          have a2 : 0 ≤ min 1 (u * R / (R / 2 ^ k)) ^ (1/20000 : ℝ) :=
            Real.rpow_nonneg (by positivity) _
          unfold share; positivity
      _ = _ := by rw [hσ]; ring
  have hq0 : ∃ q : Fin r, q ≠ a := by
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr2
    exact exists_ne a
  obtain ⟨q₀, hq₀⟩ := hq0
  constructor
  · have h1 := top_block M (fun x => cell R k x.val) (fun y => around R k (y ⟨q₀, hq₀⟩).val)
      (fun x y hxy => ?_) (b := 125) (fun y => (card_around R k _).le) hσ0 hblock
    · refine h1.trans (mul_le_mul_of_nonneg_right ?_ hσ0)
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    · have h2 : level R (fun l => (glue a x y l).val) = k := by
        by_contra hn
        exact hxy (ite_eq_right hn)
      have h3 := level_spec (R := R) (x := fun l => (glue a x y l).val) fun l =>
        (mem_slab (glue a x y l).2).1
      rw [h2] at h3
      refine cell_around hR hk fun c => ?_
      have h4 : |((glue a x y a).val c : ℝ) - (glue a x y q₀).val c| ≤ 2 * (R / 2 ^ k) := h3 a q₀ c
      rw [glue_self, glue_other a x y ⟨q₀, hq₀⟩] at h4
      exact h4
  · calc ∑ x, ∑ y, M x y ^ 2 = ∑ g ∈ grid k, ∑ x with cell R k x.val = g, ∑ y, M x y ^ 2 :=
          (sum_fiberwise_of_maps_to (fun x _ => cell_mem hR hk (mem_slab x.2).1) _).symm
      _ ≤ ∑ _g ∈ grid k, σ ^ 2 := sum_le_sum fun g _ => hblock g
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_grid k) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
