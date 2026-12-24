module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The free distance from a point to all points of a small box. It is at most
a given multiple of the scale, outside an event whose probability vanishes with
the scale. The coordinate lines are paid by exponential moments of the
amplitudes, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open Mark (Axes)
open scoped InnerProductSpace ENNReal Topology

variable {N : ℕ+} {β : ℝ}

/-- The exponential Chebyshev inequality. -/
theorem real_le_of_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hF : AEMeasurable F μ) {b : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (F ω)) ∂μ ≤ ENNReal.ofReal (Real.exp b)) (t : ℝ) :
    μ.real {ω | t ≤ F ω} ≤ Real.exp (b - t) := by
  have h1 := mul_meas_ge_le_lintegral₀ hF.exp.ennreal_ofReal (ENNReal.ofReal (Real.exp t))
  have hs : {ω | t ≤ F ω} ⊆ {ω | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (F ω))} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω)
  have h2 : ENNReal.ofReal (Real.exp t) * μ {ω | t ≤ F ω} ≤ ENNReal.ofReal (Real.exp b) :=
    (mul_le_mul_right (measure_mono hs) _).trans (h1.trans h)
  have h3 : μ {ω | t ≤ F ω} ≤ ENNReal.ofReal (Real.exp (b - t)) := by
    rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos t),
      ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne')
        (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h3

/-- The tail of the cost of the amplitudes on a segment. -/
theorem exists_segment_tail (hN : 2 ≤ N.val) (hβ : 0 ≤ β) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ p : SpinSpace N,
      ‖p‖ = 1 → ∀ (x : Site) (k : Fin 3) (n : ℕ) (t : ℝ),
        ν.toMeasure.real {σ | t ≤ segment (amplitude p σ) x k n} ≤
          Real.exp (C * (n + 1) - t / 2) := by
  obtain ⟨C, hC, h⟩ := exists_exponential N hβ (θ := 1/2) (by norm_num) (by norm_num)
  refine ⟨C * (1/2), by positivity, fun ν hν p hp x k n t => ?_⟩
  obtain ⟨E, rfl⟩ := exists_axes hN hp
  let g (j : ℕ) : Site := x + Pi.single k (j : ℤ)
  have hg : Function.Injective g := by
    intro i j hij
    have h1 := congrFun (add_left_cancel hij) k
    simpa using h1
  let S := (Finset.range (n + 1)).image g
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_range]
  have h1 := h ν hν E S (fun _ => 1/2) (fun _ => 0)
    (fun _ _ => ⟨by norm_num, le_rfl⟩) fun _ _ => ⟨le_rfl, by norm_num⟩
  simp only [zero_mul, add_zero, Finset.sum_const, hcard, nsmul_eq_mul] at h1
  have he (σ : SpinConfiguration N) : ∑ y ∈ S, 1 / 2 * toll (amplitude E.p σ) y =
      1 / 2 * segment (amplitude E.p σ) x k n := by
    rw [← Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => hg h]
    rfl
  simp only [he] at h1
  have h2 := real_le_of_exp ((measurable_segment E.p x k n).const_mul (1/2)).aemeasurable h1 (t/2)
  refine le_trans (le_of_eq ?_) (h2.trans_eq (congrArg Real.exp ?_))
  · congr 1
    ext σ
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith only [h]
  · push_cast
    ring

/-- One leg of a path inside a box. -/
private theorem leg {a : Site → ℝ} (hβ : 0 < β) (ha : IsInner a) {z w : Site} {r : ℕ} {t : ℝ}
    (h : ∀ y ∈ box r, ∀ k, segment a (z + y) k r ≤ t) (k : Fin 3) {d : ℤ} (hw : w ∈ box r)
    (hw' : w + Pi.single k d ∈ box r) (hd : |d| ≤ r) :
    distance β a (z + w) (z + (w + Pi.single k d)) ≤ bondCost β * r + 2 * t := by
  have key (w : Site) (n : ℕ) (hw : w ∈ box r) (hn : n ≤ r) :
      distance β a (z + w) (z + w + Pi.single k (n : ℤ)) ≤ bondCost β * r + 2 * t := by
    refine (distance_line hβ ha _ k n).trans (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hn) (bondCost_nonneg hβ)) (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    refine le_trans ?_ (h w hw k)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
      fun _ _ _ => toll_nonneg ha _
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [← add_assoc]
    exact key w n hw (by simpa using hd)
  · have h1 := key (w + Pi.single k (-(n:ℤ))) n hw' (by simpa using hd)
    rw [distance_comm]
    rwa [add_assoc z, add_assoc w, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero] at h1

/-- The free distance inside a box is bounded by the costs of its segments. -/
theorem distance_box {a : Site → ℝ} (hβ : 0 < β) (ha : IsInner a) {z x : Site} {r : ℕ} {t : ℝ}
    (h : ∀ y ∈ box r, ∀ k, segment a (z + y) k r ≤ t) (hx : x ∈ box r) :
    distance β a z (z + x) ≤ 3 * (bondCost β * r + 2 * t) := by
  have hb (y : Site) : y ∈ box r ↔ ∀ i, |y i| ≤ r := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hx' := (hb x).mp hx
  let w₁ : Site := 0 + Pi.single 0 (x 0)
  let w₂ : Site := w₁ + Pi.single 1 (x 1)
  have h₃ : w₂ + Pi.single 2 (x 2) = x := by
    funext i
    fin_cases i <;> simp [w₂, w₁]
  have m₀ : (0 : Site) ∈ box r := (hb 0).mpr fun i => by simp
  have m₁ : w₁ ∈ box r := (hb _).mpr fun i => by
    have := hx' 0
    fin_cases i <;> simp [w₁, this]
  have m₂ : w₂ ∈ box r := (hb _).mpr fun i => by
    have h0 := hx' 0
    have h1 := hx' 1
    fin_cases i <;> simp [w₂, w₁, h0, h1]
  have l₁ := leg hβ ha h 0 m₀ m₁ (hx' 0)
  have l₂ := leg hβ ha h 1 m₁ m₂ (hx' 1)
  have l₃ := leg hβ ha h 2 m₂ (h₃.symm ▸ hx) (hx' 2)
  rw [h₃] at l₃
  rw [add_zero] at l₁
  have t₁ := distance_triangle hβ ha z (z + w₁) (z + x)
  have t₂ := distance_triangle hβ ha (z + w₁) (z + w₂) (z + x)
  linarith only [l₁, l₂, l₃, t₁, t₂]

/-- All points of a small box have a small free distance from its centre. -/
theorem exists_near (hN : 2 ≤ N.val) (hβ : 0 < β) {θ : ℝ} (hθ : 0 < θ) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop, ∀ (ν : ProbabilityMeasure (SpinConfiguration N)),
      IsGibbsState β ν → ∀ p : SpinSpace N, ‖p‖ = 1 → ∀ z : Site,
        ν.toMeasure.real {σ | ∃ x ∈ box ⌊ρ * L⌋₊, θ * L < distance β (amplitude p σ) z (z + x)} ≤
          η := by
  obtain ⟨C, hC, h⟩ := exists_segment_tail (N := N) hN hβ.le
  have hB := bondCost_nonneg hβ
  let ρ := θ / (48 * (bondCost β + C + 1))
  have hρ : 0 < ρ := by positivity
  have hρ1 : bondCost β * ρ ≤ θ / 48 := by
    have : bondCost β * ρ = θ / 48 * (bondCost β / (bondCost β + C + 1)) := by
      simp only [ρ]
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hρ2 : C * ρ ≤ θ / 48 := by
    have : C * ρ = θ / 48 * (C / (bondCost β + C + 1)) := by
      simp only [ρ]
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨ρ, hρ, fun η hη => ?_⟩
  have hlim : Tendsto (fun L : ℝ => 3 * (2 * ρ + 1) ^ 3 * Real.exp C *
      (L ^ 3 * Real.exp (-(θ / 48) * L))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < θ / 48))
    have h2 := h1.const_mul (3 * (2 * ρ + 1) ^ 3 * Real.exp C * (θ / 48)⁻¹ ^ 3)
    rw [mul_zero] at h2
    refine h2.congr fun L => ?_
    simp only [Function.comp_apply, id_eq, neg_mul]
    field_simp
  filter_upwards [hlim.eventually_le_const hη, eventually_ge_atTop 1] with L hL hL1
  intro ν hν p hp z
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  let r := ⌊ρ * L⌋₊
  have hr : (r:ℝ) ≤ ρ * L := Nat.floor_le (by positivity)
  let t := θ * L / 12
  have hsub : ∀ᵐ σ ∂ν.toMeasure, σ ∈ {σ | ∃ x ∈ box r, θ * L < distance β (amplitude p σ) z (z + x)} →
      σ ∈ ⋃ y ∈ box r, ⋃ k : Fin 3, {σ | t ≤ segment (amplitude p σ) (z + y) k r} := by
    filter_upwards [ae_inner hβ.le hν hp] with σ hσ hm
    obtain ⟨x, hx, hxd⟩ := hm
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hcon
    have h1 := distance_box hβ hσ (fun y hy k => (hcon y hy k).le) hx
    have h2 := mul_le_mul_of_nonneg_left hr hB
    have h3 := mul_le_mul_of_nonneg_right hρ1 hL0.le
    simp only [t] at h1
    have h4 := mul_pos hθ hL0
    linarith only [h1, h2, h3, h4, hxd]
  calc _ ≤ ν.toMeasure.real (⋃ y ∈ box r, ⋃ k : Fin 3,
        {σ | t ≤ segment (amplitude p σ) (z + y) k r}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ ∑ y ∈ box r, ∑ k : Fin 3, Real.exp (C * (r + 1) - t / 2) := by
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact h ν hν p hp (z + y) k r t
    _ = 3 * (2 * (r:ℝ) + 1) ^ 3 * Real.exp (C * (r + 1) - t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Pressure.box_card,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 3 * ((2 * ρ + 1) * L) ^ 3 * (Real.exp C * Real.exp (-(θ / 48) * L)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3)
          (by norm_num)) ?_ (Real.exp_pos _).le (by positivity)
        · linarith only [hr, hL1]
        · rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h2 := mul_le_mul_of_nonneg_left hr hC
          have h3 := mul_le_mul_of_nonneg_right hρ2 hL0.le
          simp only [t]
          linarith only [h2, h3]
    _ ≤ η := by
        refine le_trans (le_of_eq ?_) hL
        ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
