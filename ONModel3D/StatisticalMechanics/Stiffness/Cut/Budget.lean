module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The weighted sum of the squared quadrant derivatives over the whole lattice,
continuity/scalar-variance/equality.md, (4). The constant does not depend on the
width of the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (shade Disintegrates)
open Markov (upper)
open scoped Topology ENNReal

variable {N : ℕ+} {β C CD Cf ε : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {q R : ℕ}
  {K : Site → SpinConfiguration N → ℝ} {w : ℝ → ℕ → Finset Site → ℝ}
  {g : Site → SpinConfiguration N → Signs → ℝ} {b : ℝ}
  {Δ : (SpinConfiguration N → ℝ) → Finset Site → Site → SpinConfiguration N → ℝ}

/-- The sum of the inverse fourth powers of the distance. -/
def totalWeight : ℝ := ∑' x : Site, (Twist.weight x ^ 4)⁻¹

theorem totalWeight_nonneg : 0 ≤ totalWeight :=
  tsum_nonneg fun x => inv_nonneg.mpr (pow_nonneg (Twist.weight_pos x).le 4)

/-- A sum over the lattice from a finite part and a decaying part. -/
theorem tsum_split_le (X : Finset Site) {Φ : Site → ℝ≥0∞} {a c : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c)
    (ha : ∑ x ∈ X, Φ x ≤ ENNReal.ofReal a)
    (hc : ∀ x ∉ X, Φ x ≤ ENNReal.ofReal (c * (Twist.weight x ^ 4)⁻¹)) :
    ∑' x, Φ x ≤ ENNReal.ofReal (a + c * totalWeight) := by
  classical
  have h0 (x : Site) : 0 ≤ c * (Twist.weight x ^ 4)⁻¹ :=
    mul_nonneg hc0 (inv_nonneg.mpr (pow_nonneg (Twist.weight_pos x).le 4))
  have h1 (x : Site) : Φ x ≤ (if x ∈ X then Φ x else 0) +
      ENNReal.ofReal (c * (Twist.weight x ^ 4)⁻¹) := by
    by_cases hx : x ∈ X
    · rw [ite_eq_left hx]
      exact le_self_add
    · rw [ite_eq_right hx, zero_add]
      exact hc x hx
  refine (tsum_le_tsum h1).trans ?_
  rw [tsum_add, ← ENNReal.ofReal_tsum_of_nonneg h0 (Twist.summable_inv_four.mul_left c),
    tsum_mul_left, ENNReal.ofReal_add ha0 (mul_nonneg hc0 totalWeight_nonneg)]
  refine add_le_add ?_ le_rfl
  rw [tsum_eq_sum (s := X) fun x hx => ite_eq_right hx]
  exact (Finset.sum_congr rfl fun x hx => ite_eq_left hx).trans_le ha

/-- The setting of a window at a large scale. -/
theorem IsGood.setting (hg : IsGood ν F Cf ε R)
    (ht : ∀ (S : Finset Site) (F : SpinConfiguration N → ℝ), Continuous F →
      DependsOn F ((S : Set Site)ᶜ) → IsLoose ν CD S F (Δ F S))
    (hw : IsMixture (extent R) (inset ε R) (w ε R)) :
    IsSetting ν CD (extent R) (inset ε R) (w ε R) F (Δ F) :=
  ⟨hw, hg.continuous, fun _ hS => hg.exterior hS, fun S hS => ht S F hg.continuous (hg.exterior hS)⟩

/-- The increments of the prediction have the budget of the random set. -/
theorem IsGood.jumps_le (hg : IsGood ν F Cf ε R) {CJ : ℝ} {p : ℕ}
    (hj : ∀ (W : Finset Site → ℝ) (ω : ℝ),
      (∀ S T, inner (extent R) (inset ε R) ⊆ S → S ⊆ T → T ⊆ outer (extent R) → W S ≤ W T) →
      W (outer (extent R)) - W (inner (extent R) (inset ε R)) ≤ ω →
      ∀ j : ℕ, (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ) →
        ∑ x ∈ box (2 * extent R), jump (extent R) (w ε R) W x (2 * 2 ^ j) ^ 2 ≤
          CJ * (2 ^ j) ^ p * ω / (ε * R) ^ 2) (hε : 0 < ε) (hR : 1 ≤ R)
    {j : ℕ} (h2 : (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ)) :
    ∑ x ∈ box (2 * extent R), jump (extent R) (w ε R) (fun T => gain ν F T) x (2 * 2 ^ j) ^ 2 ≤
      CJ * Cf / (ε * R ^ 2) * (2 ^ j) ^ p := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hup : (outer (extent R) : Set Site) ⊆ upper 0 0 := fun x hx =>
    (rim_le_iff.mp (mem_outer.mp hx)).1
  have h1 := gain_mono (ν := ν) hg.continuous hup
  refine (hj (fun T => gain ν F T) (Cf * ε)
    (fun S T _ hST _ => gain_mono hg.continuous (Finset.coe_subset.mpr hST))
    (by linarith only [h1, hg.spread]) j h2).trans_eq ?_
  field_simp

/-- The budget over the whole lattice. -/
theorem exists_budget (hr : IsReading g b) (hβ : 0 ≤ β) (hgb : IsGibbsState β ν) (hdis : Disintegrates β 0 E ν)
    (hCD : 0 ≤ CD) (ht : ∀ (S : Finset Site) (F : SpinConfiguration N → ℝ), Continuous F →
      DependsOn F ((S : Set Site)ᶜ) → IsLoose ν CD S F (Δ F S))
    (hw : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    {CJ : ℝ} (hCJ : 0 ≤ CJ) {p : ℕ} (hj : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R : ℕ in atTop,
      ∀ (W : Finset Site → ℝ) (ω : ℝ),
        (∀ S T, inner (extent R) (inset ε R) ⊆ S → S ⊆ T → T ⊆ outer (extent R) → W S ≤ W T) →
        W (outer (extent R)) - W (inner (extent R) (inset ε R)) ≤ ω →
        ∀ j : ℕ, (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ) →
          ∑ x ∈ box (2 * extent R), jump (extent R) (w ε R) W x (2 * 2 ^ j) ^ 2 ≤
            CJ * (2 ^ j) ^ p * ω / (ε * R) ^ 2)
    (hKm : ∀ x, Measurable (K x)) (hK : ∀ x η, 1 ≤ K x η) (hC : 0 ≤ C)
    (hs : ∀ᵐ η ∂(shade E ν).toMeasure, IsSignBound β E q C K η) (hq : p + 121 ≤ q)
    {F : ℕ → SpinConfiguration N → ℝ} (hCf : 1 ≤ Cf)
    (hF : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsGood ν (F R) Cf ε R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R : ℕ in atTop,
      ∑' x, ∫⁻ η, ‖respond β E g (rough β ν (extent R) (w ε R) (F R))
          (blend (extent R) (w ε R) (Δ (F R))) x η / K x η‖ₑ ^ 2 ∂(shade E ν).toMeasure ≤
        ENNReal.ofReal (B / (ε * R ^ 2)) := by
  let A := √CD + 2 * b + b * C
  let c := b * C * Cf
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hr.pos.le hC) (zero_le_one.trans hCf)
  have hCf0 : 0 ≤ Cf := zero_le_one.trans hCf
  have hΘ := totalWeight_nonneg
  refine ⟨2 * A ^ 2 * (4 * (CJ * Cf) + 1) + c ^ 2 * totalWeight, by positivity, fun ε hε => ?_⟩
  filter_upwards [hF ε hε, hw ε hε, hj ε hε, eventually_top q (by omega) Cf,
    eventually_radius hε.1 (P := 4) (q := q) (by omega), eventually_ge_atTop 1]
    with R hgood hmix hjump htop hrad hR
  obtain ⟨J, hJ1, hJ, hδ⟩ := htop
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hε0 := hε.1
  have hset := hgood.setting ht hmix
  have h1 := hset.sum_near_le hr hβ hgb hdis hs hC hCD hKm hK hJ1 (p := p) (by omega)
    (T := CJ * Cf / (ε * R ^ 2)) (by positivity)
    (fun j hjJ => hgood.jumps_le (w := w) hjump hε0 hR
      ((pow_le_pow_right₀ (by norm_num) hjJ.le).trans hJ))
    (δ := 1 / (R:ℝ) ^ 2) ((mul_le_mul_of_nonneg_left hgood.energy (by positivity)).trans hδ)
  have h2 (x : Site) (hx : x ∉ box (2 * extent R)) :
      ∫⁻ η, ‖respond β E g (rough β ν (extent R) (w ε R) (F R))
          (blend (extent R) (w ε R) (Δ (F R))) x η / K x η‖ₑ ^ 2 ∂(shade E ν).toMeasure ≤
        ENNReal.ofReal (c ^ 2 / R ^ 2 * (Twist.weight x ^ 4)⁻¹) := by
    have hxb : x ∉ band (extent R) (inset ε R) := fun hc => hx (by
      have h := mem_box.mp (mem_box_of_rim hc.1)
      exact mem_box.mpr fun i => (h i).trans (by push_cast; omega))
    obtain ⟨r, hr', hrq⟩ := hrad _ hmix x hxb
    let v := (Twist.weight x ^ 4)⁻¹
    have hv0 : 0 ≤ v := inv_nonneg.mpr (pow_nonneg (Twist.weight_pos x).le 4)
    have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Twist.one_le_weight x))
    have hpt : ∀ᵐ η ∂(shade E ν).toMeasure, ‖respond β E g (rough β ν (extent R) (w ε R) (F R))
        (blend (extent R) (w ε R) (Δ (F R))) x η / K x η‖ₑ ^ 2 ≤
          ENNReal.ofReal (c ^ 2 / R ^ 2 * v) := by
      filter_upwards [hs] with η hη
      have hK0 : 0 < K x η := one_pos.trans_le (hK x η)
      have h3 := hset.abs_respond_far hr hη hC hK hgood.sup hr'
      have h4 : |respond β E g (rough β ν (extent R) (w ε R) (F R))
          (blend (extent R) (w ε R) (Δ (F R))) x η / K x η| ≤ c / R * v := by
        rw [abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        have h5 : (R:ℝ) ^ (3/2 : ℝ) * (R:ℝ) ^ (-((4:ℕ):ℝ)) ≤ (R:ℝ)⁻¹ := by
          rw [← Real.rpow_add hR0, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        have h6 : 0 ≤ (R:ℝ) ^ (3/2 : ℝ) := Real.rpow_nonneg hR0.le _
        calc b * C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * (Cf * (R:ℝ) ^ (3/2 : ℝ)) =
              c * (R:ℝ) ^ (3/2 : ℝ) * ((r:ℝ) + 1) ^ (-(q:ℝ)) := by simp only [c]; ring
          _ ≤ c * (R:ℝ) ^ (3/2 : ℝ) * ((R:ℝ) ^ (-((4:ℕ):ℝ)) * v) :=
              mul_le_mul_of_nonneg_left hrq (mul_nonneg hc h6)
          _ = c * v * ((R:ℝ) ^ (3/2 : ℝ) * (R:ℝ) ^ (-((4:ℕ):ℝ))) := by ring
          _ ≤ c * v * (R:ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 (mul_nonneg hc hv0)
          _ = c / R * v := by ring
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) h4 2).trans ?_)
      have h7 : v ^ 2 ≤ v := by rw [sq]; exact mul_le_of_le_one_left hv0 hv1
      rw [mul_pow, div_pow]
      exact mul_le_mul_of_nonneg_left h7 (by positivity)
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine (tsum_split_le (box (2 * extent R)) (by positivity) (by positivity) h1 h2).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h8 : 1 / (R:ℝ) ^ 2 ≤ 1 / (ε * R ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_of_le_one_left (by positivity) (by linarith only [hε.2])
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * A ^ 2 + c ^ 2 * totalWeight by positivity)
  change 2 * A ^ 2 * (4 * (CJ * Cf / (ε * R ^ 2)) + 1 / R ^ 2) + c ^ 2 / R ^ 2 * totalWeight ≤ _
  calc _ = 2 * A ^ 2 * (4 * (CJ * Cf)) / (ε * R ^ 2) +
        (2 * A ^ 2 + c ^ 2 * totalWeight) * (1 / (R:ℝ) ^ 2) := by ring
    _ ≤ 2 * A ^ 2 * (4 * (CJ * Cf)) / (ε * R ^ 2) +
        (2 * A ^ 2 + c ^ 2 * totalWeight) * (1 / (ε * R ^ 2)) := add_le_add le_rfl h9
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
