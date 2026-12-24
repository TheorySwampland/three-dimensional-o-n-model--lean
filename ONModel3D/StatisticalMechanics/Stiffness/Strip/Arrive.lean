module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Kept
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Solve
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Statement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean square of the balanced potential with the speed in a slab, from the mean
square on the retained set and the paths which increase one angle at a time,
continuity/strip-tail.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Compact (Moderate)
open Retain (kept stretch stretch_pos)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β c d₀ t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

/-- The number of sites in a ring. -/
theorem card_ring_le {l ε : ℝ} {R : ℕ} (hR : 1 ≤ R) (hl : 1 ≤ l) (hε : 1 ≤ ε * R) (i : Fin 3) (s : ℝ) :
    ((ring l ε R i s).card : ℝ) ≤ 75 * ε * l ^ 2 * (R:ℝ) ^ 3 := by
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR
  let r := ⌊2 * l * R⌋₊
  have hsub : ring l ε R i s ⊆ Geometry.slab (fun _ => -(r:ℤ)) (2 * r + 1) i s (ε * R) := fun x hx => by
    obtain ⟨h1, -, h2⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_, h2⟩
    rw [← box_eq_cube]
    exact h1
  have h1 : ((ring l ε R i s).card : ℝ) ≤ (2 * (ε * R) + 1) * ((2 * r + 1 : ℕ) : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub)
      (Geometry.slab_card (by omega) (by linarith) s)
  have h2 : (r:ℝ) ≤ 2 * l * R := Nat.floor_le (by positivity)
  have h3 : (1:ℝ) ≤ l * R := one_le_mul_of_one_le_of_one_le hl hR0
  have h4 : ((2 * r + 1 : ℕ) : ℝ) ≤ 5 * (l * R) := by
    push_cast
    linarith
  refine h1.trans ((mul_le_mul (by linarith : _ ≤ 3 * (ε * R)) (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2)
    (by positivity) (by linarith)).trans_eq ?_)
  ring

theorem sqrt_le_of_one_le {a : ℝ} (h : 1 ≤ a) : √a ≤ a :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

theorem exists_speed_bound (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hw : Walk.Arrives β E ν t) (hmom : HasMoments β E ν n c d₀ L)
    (hkept : ∃ δ C l₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 1 ≤ l₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ l : ℝ, l₀ ≤ l → l ≤ (R:ℝ) ^ (201/100 : ℝ) →
        ∀ (i : Fin 3) (s : ℝ) (X : Finset Site), (∀ x ∈ X, 3/4 * l * R ≤ dist x 0 ∧
          dist x 0 ≤ 9/4 * l * R ∧ |(x i : ℝ) - s| ≤ ε * R) →
          (∑ x ∈ X, ∫ η, (if x ∈ kept β E t η then balanced β E n c d₀ L R g x η ^ 2 else 0)
            ∂(shade E ν).toMeasure) / (R:ℝ) ^ 3 ≤ C * ε * l ^ (-δ)) :
    ∃ δ C l₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 1 ≤ l₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ l : ℝ, l₀ ≤ l → l ≤ (R:ℝ) ^ (201/100 : ℝ) →
        ∀ (i : Fin 3) (s : ℝ), (∑ x ∈ ring l ε R i s, ∫ η, Walk.speed β E x η *
          balanced β E n c d₀ L R g x η ^ 2 ∂(shade E ν).toMeasure) / (R:ℝ) ^ 3 ≤ C * ε * l ^ (-δ) := by
  let μ := (shade E ν).toMeasure
  obtain ⟨Ca, ca, hca, k, h1⟩ := hw
  obtain ⟨δ₀, Ck, l₀, hδ₀, hCk, hl₀, h2⟩ := hkept
  obtain ⟨Cs, bs, hCs, hbs, h3⟩ := exists_source_moment hβ hν ha n c d₀ L
  obtain ⟨m₄, hm₄⟩ := hmom 4
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  -- the distance of the walks
  let θ : ℝ := min (δ / (4 * (k + 3))) (1/10)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ1 : θ ≤ 1/10 := min_le_right _ _
  have hθk : θ * (k + 3 : ℕ) ≤ δ / 4 := by
    have h : θ ≤ δ / (4 * (k + 3)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    push_cast
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 4 ≤ θ * M := by
    obtain ⟨M, hM⟩ := exists_nat_ge (4 / θ)
    refine ⟨M, ?_⟩
    rw [div_le_iff₀ hθ] at hM
    linarith
  obtain ⟨K₁, hK₁, p1⟩ := Retain.exists_stretch_pow hbs 4
  obtain ⟨K₂, hK₂, p2⟩ := Retain.exists_stretch_pow hca M
  let D₀ : ℝ := 125 * 2 ^ (k + 3)
  let J₀ : ℝ := Cs * (256 * K₁) + K₂ * √(max m₄ 0)
  have hJ₀ : 0 ≤ J₀ := by positivity
  refine ⟨δ / 2, max Ca 0 * (D₀ * (2 * Ck) + 75 * D₀ * J₀), max l₀ (4 * L + 8), half_pos hδ, by positivity,
    hl₀.trans (le_max_left _ _), fun ε hε => ?_⟩
  have hεR : ∀ᶠ R : ℕ in atTop, 1 ≤ ε * R :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1
  have hthin : ∀ᶠ R : ℕ in atTop, 4 * (R:ℝ) ^ (1/4 : ℝ) ≤ min ε 1 * R := by
    have h := ((tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (lt_min hε one_pos)
    filter_upwards [h.eventually_ge_atTop 4, eventually_ge_atTop 1] with R hR hR1
    have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
    have e : (R:ℝ) = (R:ℝ) ^ (3/4 : ℝ) * (R:ℝ) ^ (1/4 : ℝ) := by
      rw [← Real.rpow_add hR0]
      norm_num
    calc 4 * (R:ℝ) ^ (1/4 : ℝ) ≤ min ε 1 * (R:ℝ) ^ (3/4 : ℝ) * (R:ℝ) ^ (1/4 : ℝ) :=
          mul_le_mul_of_nonneg_right hR (by positivity)
      _ = min ε 1 * R := by rw [mul_assoc, ← e]
  filter_upwards [h2 (2 * ε) (by positivity), hεR, hthin, eventually_ge_atTop (max 1 (Span.reach n))]
    with R g2 hεR hthin hRn g hg l hl hl' i s
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hRn
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hRc : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hR3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  have hL0 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hlL : 4 * L + 8 ≤ l := (le_max_right _ _).trans hl
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  let V := balanced β E n c d₀ L R g
  let σ := balancedSource β E n c d₀ L R g
  -- the distance
  let d := ⌈l ^ θ⌉₊
  have hlθ : 1 ≤ l ^ θ := Real.one_le_rpow hl1 hθ.le
  have hd1 : l ^ θ ≤ d := Nat.le_ceil _
  have hd2 : (d:ℝ) ≤ 2 * l ^ θ := by
    have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ l ^ θ)
    change ((⌈l ^ θ⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hdr : (1:ℝ) ≤ d := hlθ.trans hd1
  have hdn : 1 ≤ d := by exact_mod_cast hdr
  have hlθR : l ^ θ ≤ (R:ℝ) ^ (1/4 : ℝ) := by
    refine (Real.rpow_le_rpow hl0.le hl' hθ.le).trans ?_
    rw [← Real.rpow_mul hR0.le]
    exact Real.rpow_le_rpow_of_exponent_le hRc (by linarith)
  have hdR : (d:ℝ) + 1 ≤ min ε 1 * R := by linarith
  have hdε : (d:ℝ) + 1 ≤ ε * R := hdR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le)
  have hd1R : (d:ℝ) + 1 ≤ R :=
    hdR.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le).trans_eq (one_mul _))
  let D : ℝ := (d:ℝ) ^ k * (2 * d + 3) ^ 3
  have hD0 : 0 ≤ D := by positivity
  have hD : D ≤ D₀ * l ^ (δ / 4) := by
    have e1 : (2 * (d:ℝ) + 3) ^ 3 ≤ (5 * d) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc D ≤ (d:ℝ) ^ k * (5 * d) ^ 3 := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = 125 * (d:ℝ) ^ (k + 3) := by ring
      _ ≤ 125 * (2 * l ^ θ) ^ (k + 3) := by gcongr
      _ = D₀ * (l ^ θ) ^ (k + 3) := by
          rw [mul_pow]
          simp only [D₀]
          ring
      _ ≤ D₀ * l ^ (δ / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
          exact Real.rpow_le_rpow_of_exponent_le hl1 hθk
  -- the ring and its neighbourhood
  let T := ring l ε R i s
  have hT (x) (hx : x ∈ T) : l * R ≤ dist x 0 ∧ dist x 0 ≤ 2 * l * R ∧ |(x i : ℝ) - s| ≤ ε * R := by
    obtain ⟨e1, e2, e3⟩ := Finset.mem_filter.mp hx
    refine ⟨e2, ?_, e3⟩
    have e4 : x ∈ move 0 (box ⌊2 * l * R⌋₊) := by
      rw [Geometry.mem_move_box]
      intro j
      rw [Pi.zero_apply, sub_zero, abs_le]
      exact (Pressure.box_mem_iff _ _).mp e1 j
    exact (Scalar.mem_cell_iff.mp e4).trans (Nat.floor_le (by positivity))
  have hnear {x y : Site} (hx : x ∈ T) {r : ℕ} (hr : r ≤ d + 1) (hy : y ∈ move x (box r)) :
      3/4 * l * R ≤ dist y 0 ∧ dist y 0 ≤ 9/4 * l * R ∧ |(y i : ℝ) - s| ≤ 2 * ε * R := by
    obtain ⟨e1, e2, e3⟩ := hT x hx
    have e4 : dist y x ≤ (d:ℝ) + 1 := (Scalar.mem_cell_iff.mp hy).trans (by exact_mod_cast hr)
    have e5 := dist_triangle x y 0
    have e6 := dist_triangle y x 0
    rw [dist_comm x y] at e5
    have e7 : 4 * (R:ℝ) ≤ l * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
    refine ⟨by linarith, by linarith, ?_⟩
    have e8 : |(y i : ℝ) - x i| ≤ (d:ℝ) + 1 := by
      have e9 := (dist_le_pi_dist y x i).trans e4
      rwa [Int.dist_eq] at e9
    have e10 := abs_sub_le (y i : ℝ) (x i) s
    linarith
  let F (y : Site) : ℝ := ∫ η, (if y ∈ kept β E t η then V y η ^ 2 else 0) ∂μ
  have hF0 (y) : 0 ≤ F y := integral_nonneg fun η => by
    change 0 ≤ if y ∈ kept β E t η then V y η ^ 2 else 0
    split_ifs <;> positivity
  let X := T.biUnion fun x => move x (box (d + 1))
  have hX := g2 g hg l ((le_max_left _ _).trans hl) hl' i s X fun y hy => by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hy
    exact hnear hx le_rfl hxy
  have hsumF : ∑ x ∈ T, ∑ y ∈ move x (box (d + 1)), F y ≤ (2 * d + 3) ^ 3 * ∑ y ∈ X, F y := by
    refine sum_cover_le T (fun x => move x (box (d + 1)))
      (fun x hx => Finset.subset_biUnion_of_mem (fun x => move x (box (d + 1))) hx) hF0 fun y I₀ hI => ?_
    refine (ball_count I₀ (d + 1) y hI).trans_eq ?_
    push_cast
    ring
  -- one site
  obtain ⟨B₁, hB₁⟩ := exists_balanced_bound hβ.le E n c d₀ L R g
  obtain ⟨B₂, hB₂⟩ := exists_source_bound (L := L) hβ.le E n c d₀ hR1 hg
  let ω : ℝ := Cs * Local.profile bs (l / 4) + Real.exp (-(ca * (d:ℝ) ^ (1/4 : ℝ))) * √(max m₄ 0)
  have hω0 : 0 ≤ ω := by
    have := (Local.profile_pos bs (l / 4)).le
    positivity
  have hsite (x) (hx : x ∈ T) : ∫ η, Walk.speed β E x η * V x η ^ 2 ∂μ ≤
      max Ca 0 * ((d:ℝ) ^ k * (∑ y ∈ move x (box (d + 1)), F y + (2 * d + 3) ^ 3 * ω)) := by
    have hVm (y) : Measurable (V y) := measurable_balanced hβ.le E hn c d₀ L R g y
    have hσm (y) : Measurable (σ y) := measurable_balancedSource hβ.le E hn c d₀ L R g y
    have e0 := h1 x d hdn V σ (max B₁ B₂) hVm hσm (fun y η => (hB₁ y η).trans (le_max_left _ _))
      (fun y η => (hB₂ y η).trans (le_max_right _ _)) (balanced_relaxes hβ.le hn hL hRn g fun y hy hyr => by
        have e1 := (hnear hx (Nat.le_succ d) hy).1
        have e2 := (Pressure.box_mem_iff _ _).mp
          (QuantumFieldTheory.SpinField.Critical.Activation.neighborhood_box _ hyr)
        have e3 : dist y 0 ≤ 2 * (L * R) + 1 := by
          rw [dist_pi_le_iff (by positivity)]
          intro j
          rw [Pi.zero_apply, dist_zero_right, Int.norm_eq_abs, abs_le]
          have := e2 j
          push_cast at this
          exact_mod_cast this
        have e4 : (4 * (L:ℝ) + 8) * R ≤ l * R := mul_le_mul_of_nonneg_right hlL hR0.le
        nlinarith)
    have hsp0 (y) (η : SpinConfiguration N) : 0 ≤ Walk.speed β E y η :=
      mul_nonneg (magnet_nonneg hβ.le le_rfl (amplitude_nonneg' _ _) y)
        (magnet_nonneg hβ.le le_rfl (amplitude_nonneg' _ _) y)
    have t2 : ∑ y ∈ move x (box d), ∫ η, Walk.speed β E y η * σ y η ^ 2 ∂μ ≤
        (2 * d + 3) ^ 3 * (Cs * Local.profile bs (l / 4)) := by
      have e1 (y) (hy : y ∈ move x (box d)) : ∫ η, Walk.speed β E y η * σ y η ^ 2 ∂μ ≤
          Cs * Local.profile bs (l / 4) := by
        have e2 := (hnear hx (Nat.le_succ d) hy).1
        have hσi : Integrable (fun η => σ y η ^ 2) μ := by
          refine Integrable.of_bound ((hσm y).pow_const 2).aestronglyMeasurable (B₂ ^ 2)
            (.of_forall fun η => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB₂ y η) 2
        refine (integral_mono_of_nonneg (.of_forall fun η => mul_nonneg (hsp0 y η) (sq_nonneg _)) hσi
          (.of_forall fun η => mul_le_of_le_one_left (sq_nonneg _) (Walk.speed_le_one β E y η hβ.le))).trans
            (h3 R hR1 g hg y (l / 4) (by positivity) fun z hz => ?_)
        have e3 : dist z 0 ≤ L * R := by
          rw [dist_pi_le_iff (by positivity)]
          intro j
          rw [Pi.zero_apply, dist_zero_right, Int.norm_eq_abs, abs_le]
          have := (Pressure.box_mem_iff _ _).mp hz j
          push_cast at this
          exact_mod_cast this
        have e4 := dist_triangle y z 0
        have e5 : (4 * (L:ℝ) + 8) * R ≤ l * R := mul_le_mul_of_nonneg_right hlL hR0.le
        have e6 : l ≤ l * R := le_mul_of_one_le_right hl0.le hRc
        nlinarith
      refine (Finset.sum_le_card_nsmul _ _ _ e1).trans ?_
      rw [nsmul_eq_mul, show (move x (box d)).card = (box d).card from Finset.card_map _, Pressure.box_card]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCs (Local.profile_pos _ _).le)
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have t3 : √(∑ y ∈ move x (box (d + 1)), ∫ η, V y η ^ 4 ∂μ) ≤ (2 * d + 3) ^ 3 * √(max m₄ 0) := by
      have e1 : ∑ y ∈ move x (box (d + 1)), ∫ η, V y η ^ 4 ∂μ ≤ (2 * d + 3) ^ 3 * max m₄ 0 := by
        have e2 (y) (_ : y ∈ move x (box (d + 1))) : ∫ η, V y η ^ 4 ∂μ ≤ max m₄ 0 := by
          refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun η => ?_)))
            ((hm₄ R hR1 g hg y).2.trans (le_max_left _ _))
          exact (Even.pow_abs (by decide) _).symm
        refine (Finset.sum_le_card_nsmul _ _ _ e2).trans_eq ?_
        rw [nsmul_eq_mul, show (move x (box (d + 1))).card = (box (d + 1)).card from Finset.card_map _,
          Pressure.box_card]
        push_cast
        ring
      refine (Real.sqrt_le_sqrt e1).trans ?_
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right (sqrt_le_of_one_le (one_le_pow₀ ?_)) (Real.sqrt_nonneg _)
      linarith
    refine e0.trans ?_
    rw [mul_assoc]
    have e1 : ∑ y ∈ move x (box (d + 1)), F y + ∑ y ∈ move x (box d), ∫ η, Walk.speed β E y η * σ y η ^ 2 ∂μ +
        Real.exp (-(ca * (d:ℝ) ^ (1/4 : ℝ))) * √(∑ y ∈ move x (box (d + 1)), ∫ η, V y η ^ 4 ∂μ) ≤
          ∑ y ∈ move x (box (d + 1)), F y + (2 * d + 3) ^ 3 * ω := by
      have e2 := mul_le_mul_of_nonneg_left t3 (Real.exp_pos (-(ca * (d:ℝ) ^ (1/4 : ℝ)))).le
      have e3 : (2 * (d:ℝ) + 3) ^ 3 * ω = (2 * d + 3) ^ 3 * (Cs * Local.profile bs (l / 4)) +
          Real.exp (-(ca * (d:ℝ) ^ (1/4 : ℝ))) * ((2 * d + 3) ^ 3 * √(max m₄ 0)) := by
        simp only [ω]
        ring
      rw [e3]
      linarith
    have e2 : 0 ≤ (d:ℝ) ^ k * (∑ y ∈ move x (box (d + 1)), F y + ∑ y ∈ move x (box d),
        ∫ η, Walk.speed β E y η * σ y η ^ 2 ∂μ + Real.exp (-(ca * (d:ℝ) ^ (1/4 : ℝ))) *
          √(∑ y ∈ move x (box (d + 1)), ∫ η, V y η ^ 4 ∂μ)) := by
      refine mul_nonneg (by positivity) (add_nonneg (add_nonneg (Finset.sum_nonneg fun y _ => hF0 y)
        (Finset.sum_nonneg fun y _ => integral_nonneg fun η => mul_nonneg (hsp0 y η) (sq_nonneg _)))
          (by positivity))
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) e2).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (by positivity)) (le_max_right _ _))
  -- the errors
  have hω1 : ω * l ^ 4 ≤ J₀ := by
    have q1 : Local.profile bs (l / 4) * l ^ 4 ≤ 256 * K₁ := by
      have e1 := p1 (l / 4) (by positivity)
      have e2 : stretch (bs / 2) (l / 4) ≤ 1 := Retain.stretch_le_one (half_pos hbs).le (by positivity)
      have e3 : (l / 4) ^ 4 * stretch bs (l / 4) ≤ K₁ :=
        e1.trans (mul_le_of_le_one_right (by linarith) e2)
      calc Local.profile bs (l / 4) * l ^ 4 = 256 * ((l / 4) ^ 4 * stretch bs (l / 4)) := by
            change stretch bs (l / 4) * l ^ 4 = _
            ring
        _ ≤ 256 * K₁ := by linarith
    have q2 : Real.exp (-(ca * (d:ℝ) ^ (1/4 : ℝ))) * l ^ 4 ≤ K₂ := by
      have e1 := p2 d (Nat.cast_nonneg d)
      have e2 : stretch (ca / 2) d ≤ 1 := Retain.stretch_le_one (half_pos hca).le (Nat.cast_nonneg d)
      have e3 : l ^ 4 ≤ (d:ℝ) ^ M := by
        refine le_trans ?_ (pow_le_pow_left₀ (by linarith) hd1 M)
        rw [← Real.rpow_natCast, ← Real.rpow_natCast (l ^ θ), ← Real.rpow_mul hl0.le]
        exact Real.rpow_le_rpow_of_exponent_le hl1 (by exact_mod_cast hM)
      calc Real.exp (-(ca * (d:ℝ) ^ (1/4 : ℝ))) * l ^ 4 ≤ stretch ca d * (d:ℝ) ^ M :=
            mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le
        _ = (d:ℝ) ^ M * stretch ca d := mul_comm _ _
        _ ≤ K₂ := e1.trans (mul_le_of_le_one_right (by linarith) e2)
    calc ω * l ^ 4 = Cs * (Local.profile bs (l / 4) * l ^ 4) +
          Real.exp (-(ca * (d:ℝ) ^ (1/4 : ℝ))) * l ^ 4 * √(max m₄ 0) := by
            simp only [ω]
            ring
      _ ≤ J₀ := add_le_add (mul_le_mul_of_nonneg_left q1 hCs)
          (mul_le_mul_of_nonneg_right q2 (Real.sqrt_nonneg _))
  have hsum : (∑ x ∈ T, ∫ η, Walk.speed β E x η * V x η ^ 2 ∂μ) / (R:ℝ) ^ 3 ≤
      max Ca 0 * (D * ((∑ y ∈ X, F y) / (R:ℝ) ^ 3 + (T.card : ℝ) / (R:ℝ) ^ 3 * ω)) := by
    rw [div_le_iff₀ hR3]
    refine (Finset.sum_le_sum hsite).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have e1 := mul_le_mul_of_nonneg_left (add_le_add_left hsumF ((T.card : ℝ) * ((2 * d + 3) ^ 3 * ω)))
      (by positivity : 0 ≤ (d:ℝ) ^ k)
    refine (mul_le_mul_of_nonneg_left e1 (le_max_right Ca 0)).trans_eq ?_
    simp only [D]
    field_simp
  refine walk_numbers (δ₀ := δ₀) (le_max_right Ca 0) hD0 (by positivity) hCk hJ₀ hε.le hl1 hδ1 hδ
    (min_le_left _ _) hD hω0 hω1 hX ?_ hsum
  rw [div_le_iff₀ hR3]
  exact card_ring_le hR1 hl1 hεR i s

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
