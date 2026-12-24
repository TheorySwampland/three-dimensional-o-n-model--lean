module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Total
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Burden
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Energy
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Scale
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean square of the balanced potential over the retained sites of a slab in a shell
far outside the source is at most the relative thickness times a negative power of
the distance, continuity/strip-tail.md (7). -/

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
open Retain (HasRetainedSet HasReach obstacle kept)
open Stiffness.Geometry (bondsIn slab Tame traceConst)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β c d₀ t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

theorem card_halo_le {R b : ℕ} (hR : 1 ≤ R) (hb : b ≤ R) (z : Site) :
    ((halo R b z).card : ℝ) ≤ 125 * (R:ℝ) ^ 3 := by
  have h : halo R b z ⊆ move ((R:ℤ) • z) (box (2 * R)) := fun y hy => by
    rw [Geometry.mem_move_box]
    intro j
    have h1 := halo_sub hb hy j
    push_cast
    exact h1
  have h1 := Finset.card_le_card h
  rw [show (move ((R:ℤ) • z) (box (2 * R))).card = (box (2 * R)).card from Finset.card_map _,
    Pressure.box_card] at h1
  have h2 : ((halo R b z).card : ℝ) ≤ (2 * (2 * R) + 1) ^ 3 := by exact_mod_cast h1
  have h3 : (1:ℝ) ≤ R := by exact_mod_cast hR
  refine h2.trans ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ 5 * (R:ℝ)) 3).trans_eq ?_)
  ring

/-- The expectation of a combination of four functions. -/
theorem integral_combo_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → ℝ}
    {κ α γ a₁ a₂ a₃ a₄ : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (i₁ : Integrable f₁ μ)
    (i₂ : Integrable f₂ μ) (i₃ : Integrable f₃ μ) (i₄ : Integrable f₄ μ) (h₁ : ∫ ω, f₁ ω ∂μ ≤ a₁)
    (h₂ : ∫ ω, f₂ ω ∂μ ≤ a₂) (h₃ : ∫ ω, f₃ ω ∂μ ≤ a₃) (h₄ : ∫ ω, f₄ ω ∂μ ≤ a₄) :
    Integrable (fun ω => κ * (2 * f₁ ω + α * f₂ ω + γ * f₃ ω) + f₄ ω) μ ∧
      ∫ ω, (κ * (2 * f₁ ω + α * f₂ ω + γ * f₃ ω) + f₄ ω) ∂μ ≤ κ * (2 * a₁ + α * a₂ + γ * a₃) + a₄ := by
  have j₁ : Integrable (fun ω => 2 * f₁ ω + α * f₂ ω) μ := (i₁.const_mul 2).add (i₂.const_mul α)
  have j₂ : Integrable (fun ω => 2 * f₁ ω + α * f₂ ω + γ * f₃ ω) μ := j₁.add (i₃.const_mul γ)
  refine ⟨(j₂.const_mul κ).add i₄, ?_⟩
  rw [integral_add (j₂.const_mul κ) i₄, integral_const_mul, integral_add j₁ (i₃.const_mul γ),
    integral_add (i₁.const_mul 2) (i₂.const_mul α), integral_const_mul, integral_const_mul,
    integral_const_mul]
  gcongr

theorem exists_kept_bound (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hn : 1 ≤ n)
    (hs : Span.HasSpan β E ν n) (hr : HasRetainedSet β E ν t)
    (hreg : ∀ᵐ η ∂(shade E ν).toMeasure,
      Tame (obstacle β E t η η) ∧ ∀ x, HasReach (obstacle β E t η η) x)
    (hdec : Shell.Decays β E ν) (hmean : SmallMeans β E ν n c d₀ L) (hmom : HasMoments β E ν n c d₀ L) :
    ∃ δ C l₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 1 ≤ l₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ l : ℝ, l₀ ≤ l → l ≤ (R:ℝ) ^ (201/100 : ℝ) →
        ∀ (i : Fin 3) (s : ℝ) (X : Finset Site), (∀ x ∈ X, 3/4 * l * R ≤ dist x 0 ∧
          dist x 0 ≤ 9/4 * l * R ∧ |(x i : ℝ) - s| ≤ ε * R) →
          (∑ x ∈ X, ∫ η, (if x ∈ kept β E t η then balanced β E n c d₀ L R g x η ^ 2 else 0)
            ∂(shade E ν).toMeasure) / (R:ℝ) ^ 3 ≤ C * ε * l ^ (-δ) := by
  let μ := (shade E ν).toMeasure
  let m := ⟪E.p, magnetization ν⟫_ℝ
  have hm : 0 < m := ha.positive
  have ht : 0 < t := hr.positive
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 300 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 8000 := ⟨_, rfl⟩
  obtain ⟨δ₁, C₁, l₁, hδ₁, h1⟩ := hmean
  obtain ⟨C₂, hC₂, h2⟩ := exists_balanced_annulus hdec hβ.le hn c d₀ L
  obtain ⟨C₃, hC₃, h3⟩ := exists_crowd_square hs.measurable hs.tail
  choose m₀ hm₀ using hmom
  have hmod {R : ℕ} (hR : 1 ≤ R) {g : Site → ℝ} (hg : ∀ x, |g x| ≤ 1) (x : Site) :
      Moderate μ m₀ (balanced β E n c d₀ L R g x) :=
    ⟨(measurable_balanced hβ.le E hn c d₀ L R g x).aestronglyMeasurable,
      fun q => (hm₀ q R hR g hg x).1, fun q => (hm₀ q R hR g hg x).2⟩
  obtain ⟨C₄, hC₄, h4⟩ := exists_heavy_tile hr m₀ q
  obtain ⟨C₅, hC₅, h5⟩ := exists_fair hβ hν ha hr m₀ p
  obtain ⟨J₁, j1⟩ := hs.site
  obtain ⟨J₂, j2⟩ := hs.bond
  let J := max (max J₁ J₂) 0
  have hJ : 0 ≤ J := le_max_right _ _
  -- the constants
  let τ := traceConst (3/2) (m / 2)
  have hτ : 0 ≤ τ := by
    have hS := Geometry.sobolevConst_pos (p := 3/2) (by norm_num) (by norm_num)
    simp only [τ, traceConst]
    positivity
  let A₁ : ℝ := 2 * (2 * (3 * J * (20 + t⁻¹ ^ 2))) * (729 * (2 * Span.reach n + 1) ^ 3)
  let A₂ : ℝ := 729 * (3 * rowConst * (2 * β * t ^ 2)⁻¹)
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by
    have := rowConst_nonneg
    positivity
  let mS : ℕ → ℝ := fun q => m₀ (2 * q) + m₀ (2 * q)
  let B₁ : ℝ := τ * 2 * (2 * max C₁ 0 + (432 * A₁ + A₂) * C₂ + C₃ * 10 ^ 18) + 343 * C₄
  let B₂ : ℝ := 6859 * √(7202 * C₅) * √(mS 2)
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  let δ := min δ₁ (1/200)
  have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
  refine ⟨δ, B₁ + B₂, max l₁ 12, hδ, by positivity, (by norm_num : (1:ℝ) ≤ 12).trans (le_max_right _ _),
    fun ε hε => ?_⟩
  have hεR : ∀ᶠ R : ℕ in atTop, 1 ≤ ε * R :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1
  filter_upwards [h1, h2, eventually_scale, hεR, eventually_ge_atTop (max 1 (Span.reach n))]
    with R g1 g2 g3 hεR hRn g hg l hl hl' i s X hX
  -- sizes
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hRn
  have hRr : Span.reach n ≤ R := (le_max_right _ _).trans hRn
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hRc : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hR3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  have hl12 : 12 ≤ l := (le_max_right _ _).trans hl
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hlR : l ≤ (R:ℝ) ^ 3 := by
    refine hl'.trans ((Real.rpow_le_rpow_of_exponent_le hRc (by norm_num : (201/100:ℝ) ≤ 3)).trans_eq ?_)
    exact_mod_cast Real.rpow_natCast (R:ℝ) 3
  obtain ⟨hbR, hT2, hTb⟩ := g3
  obtain ⟨b1, b2, b3⟩ := range_bounds hR1
  let b := range R
  let T := limit R
  let Λ : ℝ := l ^ (1/200 : ℝ)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hl0 _
  let ϑ : ℝ := l ^ (-δ)
  have hϑ : 0 < ϑ := Real.rpow_pos_of_pos hl0 _
  have hsmall {a : ℝ} (h : a ≤ -δ) : l ^ a ≤ ϑ := Real.rpow_le_rpow_of_exponent_le hl1 h
  have hδ2 : δ ≤ 1/200 := min_le_right _ _
  let V := balanced β E n c d₀ L R g
  have hVm (x) : Measurable (V x) := measurable_balanced hβ.le E hn c d₀ L R g x
  obtain ⟨BV, hBV⟩ := exists_balanced_bound hβ.le E n c d₀ L R g
  let S := X.image (tileOf R)
  let r₀ := ⌈8 * l * R⌉₊
  have hlRpos : 0 < l * R := by positivity
  have hr1 : 8 * l * R ≤ r₀ := Nat.le_ceil _
  have hr2 : (r₀ : ℝ) ≤ 9 * (l * R) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * l * R)
    have h' : 1 ≤ l * R := one_le_mul_of_one_le_of_one_le hl1 hRc
    change ((⌈8 * l * R⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  let Ω := box r₀
  let Φ : Finset LatticeBond := (Ω ×ˢ (Finset.univ : Finset (Fin 3))).filter fun f =>
    l * R / 8 ≤ dist f.1 0 ∧ dist f.1 0 ≤ 8 * l * R
  have hmemΩ {y : Site} (hy : dist y 0 ≤ 8 * l * R) : y ∈ Ω := by
    have h : y ∈ move 0 (box r₀) := Scalar.mem_cell_iff.mpr (hy.trans hr1)
    rw [Geometry.mem_move_box] at h
    rw [Pressure.box_mem_iff]
    intro j
    have h' := abs_le.mp (h j)
    rwa [Pi.zero_apply, sub_zero] at h'
  have hrange {x : Site} (hx : x ∈ X) {y : Site} (hy : dist x y ≤ 4 * R) :
      l * R / 8 ≤ dist y 0 ∧ dist y 0 ≤ 8 * l * R := by
    obtain ⟨e1, e2, -⟩ := hX x hx
    have e3 := dist_triangle x y 0
    have e4 := dist_triangle y x 0
    rw [dist_comm y x] at e4
    have e5 : 12 * (R:ℝ) ≤ l * R := mul_le_mul_of_nonneg_right hl12 hR0.le
    constructor <;> linarith
  have hXΩ : X ⊆ Ω := fun x hx => hmemΩ (hrange hx (by rw [dist_self]; positivity)).2
  have hcΩ : (Ω.card : ℝ) ≤ 6859 * l ^ 3 * (R:ℝ) ^ 3 := by
    rw [Pressure.box_card]
    push_cast
    have h : 2 * (r₀:ℝ) + 1 ≤ 19 * (l * R) := by
      have h' : 1 ≤ l * R := one_le_mul_of_one_le_of_one_le hl1 hRc
      linarith
    refine (pow_le_pow_left₀ (by positivity) h 3).trans_eq (by ring)
  have hSd (z) (hz : z ∈ S) : l * R / 2 ≤ dist ((R:ℤ) • z) 0 ∧ dist ((R:ℤ) • z) 0 ≤ 3 * l * R := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨e1, e2, -⟩ := hX x hx
    have h0 : (R:ℤ) • tileOf R x ∈ tile R (tileOf R x) := by
      rw [tile, Geometry.mem_cube]
      intro j
      have : (0:ℤ) < R := by exact_mod_cast hR1
      constructor <;> linarith
    have e6 := dist_tile (mem_tileOf hR1 x) h0
    have e3 := dist_triangle x ((R:ℤ) • tileOf R x) 0
    have e4 := dist_triangle ((R:ℤ) • tileOf R x) x 0
    rw [dist_comm ((R:ℤ) • tileOf R x) x] at e4
    have e5 : 12 * (R:ℝ) ≤ l * R := mul_le_mul_of_nonneg_right hl12 hR0.le
    constructor <;> linarith
  have hSc : (S.card : ℝ) ≤ 343 * l ^ 3 := card_tiles_le hR1 hl1 fun z hz => (hSd z hz).2
  -- the four functions
  let f₁ (η : SpinConfiguration N) : ℝ := ∑ z ∈ S,
    ((∑ x ∈ tile R z, height β 0 (amplitude E.p η) x * V x η) / (R:ℝ) ^ 3) ^ 2
  let f₂ (η : SpinConfiguration N) : ℝ := ∑ f ∈ Φ, rise β E V f η
  let f₃ (η : SpinConfiguration N) : ℝ := ∑ z ∈ S, crowd β E n T (halo R b z) η ^ 2
  let f₄ (η : SpinConfiguration N) : ℝ := ∑ z ∈ S, (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R),
    moved β E t η (fun x => V x η) x ^ 2) / (R:ℝ) ^ 3 * (burden β E t R z η / Λ ^ 3) ^ q
  have k₁ : Integrable f₁ μ ∧ ∫ η, f₁ η ∂μ ≤ max C₁ 0 * ϑ := by
    have hi (z) : Integrable (fun η => ((∑ x ∈ tile R z, height β 0 (amplitude E.p η) x * V x η) /
        (R:ℝ) ^ 3) ^ 2) μ := by
      have hmz : Measurable fun η => ((∑ x ∈ tile R z, height β 0 (amplitude E.p η) x * V x η) /
          (R:ℝ) ^ 3) ^ 2 := ((Finset.measurable_fun_sum _ fun x _ =>
            (measurable_height' hβ.le E.p x).mul (hVm x)).div_const _).pow_const 2
      refine Integrable.of_bound hmz.aestronglyMeasurable (((tile R z).card * BV / (R:ℝ) ^ 3) ^ 2)
        (.of_forall fun η => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_div, abs_of_pos hR3]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ BV fun x _ => ?_).trans_eq (nsmul_eq_mul _ _))) hR3.le
      have h := height_mem hβ.le E η x
      rw [abs_mul, abs_of_nonneg h.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (hBV x η)
    refine ⟨integrable_finsetSum _ fun z _ => hi z, ?_⟩
    rw [integral_finsetSum _ fun z _ => hi z]
    refine (g1 g hg l ((le_max_left _ _).trans hl) hl' S hSd).trans ?_
    exact mul_le_mul (le_max_left _ _) (hsmall (neg_le_neg (min_le_left _ _)))
      (Real.rpow_nonneg hl0.le _) (le_max_right _ _)
  have k₂ : Integrable f₂ μ ∧ ∫ η, f₂ η ∂μ ≤ C₂ * R * l ^ (-(1/100) : ℝ) := by
    obtain ⟨e1, e2⟩ := g2 g hg l (by linarith) hl' Φ fun f hf => (Finset.mem_filter.mp hf).2
    refine ⟨integrable_finsetSum _ fun f _ => e1 f, ?_⟩
    rw [integral_finsetSum _ fun f _ => e1 f]
    exact e2
  let D : ℝ := (2 * b + 1) ^ 3 * (125 * (R:ℝ) ^ 3) * T ^ (-(9/5) : ℝ) +
    (125 * (R:ℝ) ^ 3) ^ 2 * T ^ (-(18/5) : ℝ)
  have hT0 : 0 < T := by linarith
  have hD : 0 ≤ D := by positivity
  have k₃ : Integrable f₃ μ ∧ ∫ η, f₃ η ∂μ ≤ 343 * l ^ 3 * (C₃ * D) := by
    have hi (Y : Finset Site) : Integrable (fun η => crowd β E n T Y η ^ 2) μ := by
      refine Integrable.of_bound ((measurable_crowd hs.measurable T Y).pow_const 2).aestronglyMeasurable
        ((Y.card : ℝ) ^ 2) (.of_forall fun η => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (crowd_mem β E n T Y η).1 (crowd_mem β E n T Y η).2 2
    refine ⟨integrable_finsetSum _ fun z _ => hi _, ?_⟩
    rw [integral_finsetSum _ fun z _ => hi _]
    have e1 (z) (_ : z ∈ S) : ∫ η, crowd β E n T (halo R b z) η ^ 2 ∂μ ≤ C₃ * D := by
      refine (h3 T hT2 b hTb (halo R b z)).trans (mul_le_mul_of_nonneg_left ?_ hC₃)
      have e2 := card_halo_le hR1 (by omega : b ≤ R) z
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity))
        (by positivity)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) e2 2)
          (by positivity))
    refine (Finset.sum_le_card_nsmul _ _ _ e1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hSc (by positivity)
  have k₄ : Integrable f₄ μ ∧ ∫ η, f₄ η ∂μ ≤ 343 * C₄ * ε * ϑ := by
    have e1 (z) := h4 V (fun x => hmod hR1 hg x) R hR1 ε Λ hεR hΛ z i s
    refine ⟨integrable_finsetSum _ fun z _ => (e1 z).1, ?_⟩
    rw [integral_finsetSum _ fun z _ => (e1 z).1]
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => (e1 z).2).trans ?_
    rw [nsmul_eq_mul]
    have e2 : (Λ ^ 3) ^ q = l ^ (9/2 : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le, hq]
      norm_num
    rw [e2]
    have e3 : l ^ 3 / l ^ (9/2 : ℝ) ≤ ϑ := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hl0]
      refine hsmall ?_
      push_cast
      linarith
    calc (S.card : ℝ) * (C₄ * ε / l ^ (9/2 : ℝ)) ≤ 343 * l ^ 3 * (C₄ * ε / l ^ (9/2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hSc (by positivity)
      _ = 343 * C₄ * ε * (l ^ 3 / l ^ (9/2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)
  let α := toll β J t T Λ n R b
  let γ : ℝ := 16 * (b:ℝ) ^ 2 * (2 * b + 1) ^ 6 / (R:ℝ) ^ 6
  have hα : 0 ≤ α := by
    have := rowConst_nonneg
    simp only [α, toll]
    positivity
  have hγ : 0 ≤ γ := by positivity
  let κ := τ * (ε + 1 / R)
  have hκ : 0 ≤ κ := by positivity
  obtain ⟨hGi, hG⟩ := integral_combo_le hκ hα hγ k₁.1 k₂.1 k₃.1 k₄.1 k₁.2 k₂.2 k₃.2 k₄.2
  -- the exceptional environments
  let A : Set (SpinConfiguration N) := {η | Fair β E t m R b Ω S (fun x => V x η) η}
  have hA : MeasurableSet A := measurableSet_fair hβ.le hr hVm m R b Ω S
  let P : ℝ := C₅ * (Ω.card / (b:ℝ) ^ p + S.card / (R:ℝ) ^ p)
  have hP : μ.real Aᶜ ≤ P := h5 V (fun x => hmod hR1 hg x) R b Ω S hR1 b1
  let Y (x : Site) (η : SpinConfiguration N) : ℝ := if x ∈ kept β E t η then V x η ^ 2 else 0
  have hY0 (x) (η) : 0 ≤ Y x η := by
    simp only [Y]
    split_ifs <;> positivity
  have hYm (x) : Measurable (Y x) :=
    Measurable.ite (hr.stationary.measurable_kept x) ((hVm x).pow_const 2) measurable_const
  have hYi (x) : Integrable (Y x) μ := by
    refine Integrable.of_bound (hYm x).aestronglyMeasurable (BV ^ 2) (.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (hY0 x η)]
    simp only [Y]
    split_ifs
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBV x η) 2
    · positivity
  have hsq (x) : Moderate μ mS fun η => V x η ^ 2 := by
    have h := (hmod hR1 hg x).mul (hmod hR1 hg x)
    simp only [← sq] at h
    exact h
  have hbad (x) : ∫ η, Aᶜ.indicator (Y x) η ∂μ ≤ √P * √(mS 2) := by
    refine (integral_mono ((hYi x).indicator hA.compl) (((hsq x).integrable_one.abs).indicator hA.compl)
      fun η => Set.indicator_le_indicator ?_).trans
        (Compact.integral_indicator_le (hsq x) hA.compl.nullMeasurableSet hP)
    simp only [Y]
    split_ifs
    · exact le_abs_self _
    · exact abs_nonneg _
  -- the pointwise bound
  have hpt : ∀ᵐ η ∂μ, (∑ x ∈ X, Y x η) / (R:ℝ) ^ 3 ≤
      (κ * (2 * f₁ η + α * f₂ η + γ * f₃ η) + f₄ η) + (∑ x ∈ X, Aᶜ.indicator (Y x) η) / (R:ℝ) ^ 3 := by
    filter_upwards [j1, j2, hreg] with η e1 e2 e3
    have hen (v : Site → ℝ) (i : Site) : 0 ≤ Span.energyAt β E n i v η :=
      Finset.sum_nonneg fun e _ => mul_nonneg (conductance_mem hβ.le E e η).1 (sq_nonneg _)
    have hDc (i) : 0 ≤ Span.cost β E n i η := zero_le_one.trans (Span.one_le_cost hβ.le E n i η)
    by_cases hη : η ∈ A
    · have hready : IsReady β J t E n η := by
        refine ⟨fun v i k => (e1 v i k).trans ?_, fun v i e he f hf => (e2 v i e he f hf).trans ?_, e3.1,
          e3.2, fun x hx => (hr.high η x hx x (by rw [dist_self]; norm_num)).1⟩
        · rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            (mul_nonneg (hDc i) (hen v i))
        · rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (mul_nonneg (hDc i) (hen v i))
      have h := tiles_le (V := V) (ε := ε) (T := T) (Λ := Λ) (Φ := Φ) hβ hJ ht hT0.le hm hε.le hΛ hready
        b1 hbR hRr q (fun x hx => (hX x hx).2.2) (fun x hx y hy => hmemΩ (hrange hx hy).2)
          (fun x hx f hf => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hmemΩ (hrange hx hf).2, Finset.mem_univ _⟩, hrange hx hf⟩) hη
      refine h.trans (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun x _ =>
        Set.indicator_nonneg (fun η _ => hY0 x η) η) hR3.le))
    · have h : ∑ x ∈ X, Y x η = ∑ x ∈ X, Aᶜ.indicator (Y x) η :=
        Finset.sum_congr rfl fun x _ => (Set.indicator_of_mem (show η ∈ Aᶜ from hη) _).symm
      rw [h]
      refine le_add_of_nonneg_left (add_nonneg (mul_nonneg hκ (add_nonneg (add_nonneg ?_ ?_) ?_)) ?_)
      · exact mul_nonneg zero_le_two (Finset.sum_nonneg fun z _ => sq_nonneg _)
      · exact mul_nonneg hα (Finset.sum_nonneg fun f _ => rise_nonneg hβ.le V f η)
      · exact mul_nonneg hγ (Finset.sum_nonneg fun z _ => sq_nonneg _)
      · refine Finset.sum_nonneg fun z _ => mul_nonneg (div_nonneg (Finset.sum_nonneg fun x _ =>
          sq_nonneg _) hR3.le) (pow_nonneg (div_nonneg (burden_nonneg β E t R z η) (by positivity)) q)
  have hBi : Integrable (fun η => (∑ x ∈ X, Aᶜ.indicator (Y x) η) / (R:ℝ) ^ 3) μ :=
    (integrable_finsetSum _ fun x _ => (hYi x).indicator hA.compl).div_const _
  have hmain : (∑ x ∈ X, ∫ η, Y x η ∂μ) / (R:ℝ) ^ 3 ≤
      (κ * (2 * (max C₁ 0 * ϑ) + α * (C₂ * R * l ^ (-(1/100) : ℝ)) + γ * (343 * l ^ 3 * (C₃ * D))) +
        343 * C₄ * ε * ϑ) + X.card * (√P * √(mS 2)) / (R:ℝ) ^ 3 := by
    rw [← integral_finsetSum _ fun x _ => hYi x, ← integral_div]
    have h := integral_mono_ae ((integrable_finsetSum X fun x _ => hYi x).div_const ((R:ℝ) ^ 3))
      (hGi.add hBi) hpt
    refine h.trans ?_
    rw [integral_add' hGi hBi, integral_div, integral_finsetSum _ fun x _ => (hYi x).indicator hA.compl]
    refine add_le_add hG (div_le_div_of_nonneg_right ?_ hR3.le)
    exact (Finset.sum_le_card_nsmul _ _ _ fun x _ => hbad x).trans_eq (nsmul_eq_mul _ _)
  refine hmain.trans ?_
  -- the numbers
  have hinv : 1 / (R:ℝ) ≤ ε := by
    rw [div_le_iff₀ hR0]
    exact hεR
  have hinvϑ : 1 / (R:ℝ) ≤ ϑ := by
    have h := (inv_le_rpow hR1 hl1 hl').trans (hsmall (neg_le_neg hδ2))
    refine le_trans ?_ h
    rw [one_div]
    exact inv_anti₀ (by positivity) ((Real.rpow_le_rpow_of_exponent_le hRc (by norm_num)).trans_eq
      (Real.rpow_one _))
  have n₁ : κ ≤ τ * 2 * ε := by
    simp only [κ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hτ
  have n₂ : α * (C₂ * R * l ^ (-(1/100) : ℝ)) ≤ (432 * A₁ + A₂) * C₂ * ϑ := by
    have e1 : α * R = A₁ * (b * T * (2 * b + 1) ^ 3 / (R:ℝ) ^ 3 * R) + Λ * A₂ := by
      simp only [α, toll, A₁, A₂]
      field_simp
    have e2 := mul_le_mul_of_nonneg_left (range_energy hR1) hA₁
    have e3 : Λ * l ^ (-(1/100) : ℝ) ≤ ϑ := by
      simp only [Λ]
      rw [← Real.rpow_add hl0]
      refine hsmall ?_
      linarith
    have e4 : l ^ (-(1/100) : ℝ) ≤ ϑ := hsmall (by linarith)
    have e5 : 0 ≤ l ^ (-(1/100) : ℝ) := Real.rpow_nonneg hl0.le _
    calc α * (C₂ * R * l ^ (-(1/100) : ℝ)) = C₂ * (α * R * l ^ (-(1/100) : ℝ)) := by ring
      _ ≤ C₂ * ((A₁ * 432 + Λ * A₂) * l ^ (-(1/100) : ℝ)) := by
          rw [e1]
          gcongr
      _ = C₂ * (A₁ * 432 * l ^ (-(1/100) : ℝ) + A₂ * (Λ * l ^ (-(1/100) : ℝ))) := by ring
      _ ≤ C₂ * (A₁ * 432 * ϑ + A₂ * ϑ) := by gcongr
      _ = _ := by ring
  have n₃ : γ * (343 * l ^ 3 * (C₃ * D)) ≤ C₃ * 10 ^ 18 * ϑ := by
    have e1 := (range_crowd hR1 hl1 hl').trans
      (mul_le_mul_of_nonneg_left (hsmall (neg_le_neg hδ2)) (by norm_num))
    calc γ * (343 * l ^ 3 * (C₃ * D)) = C₃ * (γ * (343 * l ^ 3 * D)) := by ring
      _ ≤ C₃ * (10 ^ 18 * ϑ) := mul_le_mul_of_nonneg_left e1 hC₃
      _ = _ := by ring
  have n₄ : X.card * (√P * √(mS 2)) / (R:ℝ) ^ 3 ≤ B₂ * ε * ϑ := by
    have hl3 : l ^ 3 ≤ (R:ℝ) ^ 9 := (pow_le_pow_left₀ hl0.le hlR 3).trans_eq (by ring)
    have e2 : (R:ℝ) ^ 40 ≤ (b:ℝ) ^ p := by
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) b2 p)
      rw [← Real.rpow_natCast ((R:ℝ) ^ (1/200 : ℝ)), ← Real.rpow_mul hR0.le, hp,
        ← Real.rpow_natCast (R:ℝ) 40]
      norm_num
    have e3 : (R:ℝ) ^ 40 ≤ (R:ℝ) ^ p := pow_le_pow_right₀ hRc (by omega)
    exact exceptional_le hRc hl3 hC₅ (Real.sqrt_nonneg _)
      (le_trans (by exact_mod_cast Finset.card_le_card hXΩ) hcΩ) hcΩ hSc e2 e3
        hε.le hinv hinvϑ
  exact combine_le (d := 343 * C₄) hκ hϑ.le (le_max_right C₁ 0) (by positivity) (by positivity) n₁ n₂ n₃ n₄

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
