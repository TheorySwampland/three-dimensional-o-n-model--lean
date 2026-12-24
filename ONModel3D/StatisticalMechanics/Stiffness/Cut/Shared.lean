module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Actual
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The averaged prediction as an input of the comparison of the quadrant
rotation with the rotation of the actual spins. Its conditional covariances with
the products of neighbouring spins have the same budget as its derivatives,
continuity/plane-stiffness.md, (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (shade cover quench)
open Decouple (Budget shared twirl)
open scoped Topology ENNReal InnerProductSpace

variable {N : ℕ+} {β C CD Cf CJ ε : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q p R : ℕ} {K : Site → SpinConfiguration N → ℝ} {w : ℝ → ℕ → Finset Site → ℝ}
  {Δ : (SpinConfiguration N → ℝ) → Finset Site → Site → SpinConfiguration N → ℝ}
  {F : ℕ → SpinConfiguration N → ℝ}

theorem continuous_twirl (E : Axes N) (x y : Site) : Continuous (twirl E x y) := by
  have h (v : SpinSpace N) (z : Site) : Continuous fun σ : SpinConfiguration N => ⟪v, (σ z).val⟫_ℝ :=
    continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply z))
  exact ((h E.p x).mul (h E.q y)).sub ((h E.q x).mul (h E.p y))

/-- The product of two neighbouring spins as a local reading of the signs. -/
def bondReading (E : Axes N) (i : Fin 3) (x : Site) (η : SpinConfiguration N) (ω : Signs) : ℝ :=
  lift E (twirl E x (x + Pi.single i 1)) η ω

theorem isReading_bond (E : Axes N) (i : Fin 3) : IsReading (bondReading E i) 2 where
  pos := two_pos
  continuous x := continuous_lift (continuous_twirl E _ _)
  reads x η := by
    have hd : DependsOn (twirl E x (x + Pi.single i 1)) (cell x 1 : Set Site) := fun σ τ h => by
      have h1 := h x (Finset.mem_coe.mpr (self_mem_cell x 1))
      have h2 := h (x + Pi.single i 1) (Finset.mem_coe.mpr
        (mem_cell_of_adjacent (Directional.mem_adjacent.mpr ⟨i, .inl rfl⟩)))
      simp only [twirl, h1, h2]
    exact readsSigns_lift hd η
  bound x η ω := by
    have h {v : SpinSpace N} (hv : ‖v‖ = 1) (σ : SpinConfiguration N) (z : Site) :
        |⟪v, (σ z).val⟫_ℝ| ≤ 1 := (amplitude_mem hv σ z).2
    have hm {a c : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1) : |a * c| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ha hc (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    let σ := Color.paint E ω.1 ω.2 (cover E η)
    have h1 := hm (h E.norm_p σ x) (h E.norm_q σ (x + Pi.single i 1))
    have h2 := hm (h E.norm_q σ x) (h E.norm_p σ (x + Pi.single i 1))
    refine (abs_sub _ _).trans ?_
    linarith only [h1, h2]

theorem shared_eq {H : SpinConfiguration N → ℝ} (hH : Continuous H) (i : Fin 3) (x : Site)
    (σ : SpinConfiguration N) : shared β E H (twirl E x (x + Pi.single i 1)) σ =
      respond β E (bondReading E i) H 0 x σ := by
  have hG := continuous_twirl E x (x + Pi.single i 1)
  have h0 : ∫ ω : Signs, ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign (ω.1 x) *
      ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign (ω.2 x) *
        (0 : Site → SpinConfiguration N → ℝ) x (Color.paint E ω.1 ω.2 (cover E σ))
          ∂signLaw β E σ = 0 := by simp
  have h1 := quench_eq (β := β) (E := E) (f := fun τ => H τ * twirl E x (x + Pi.single i 1) τ)
    (hH.mul hG) σ
  rw [shared, h1, quench_eq hH, quench_eq hG, respond, h0, zero_add]
  rfl

theorem IsWeight.integrable_pow (hK : IsWeight E ν K) (ht : IsTranslationInvariant ν) (x : Site) (m : ℕ) :
    Integrable (fun η => K x η ^ m) (shade E ν).toMeasure ∧
      ∫ η, K x η ^ m ∂(shade E ν).toMeasure = ∫ η, K 0 η ^ m ∂(shade E ν).toMeasure := by
  have hs := shade_shift (E := E) ht x
  have he : (fun η => K x η ^ m) = (fun η => K 0 η ^ m) ∘ fun (η : SpinConfiguration N) y => η (x + y) :=
    funext fun η => by rw [hK.covariant x]; rfl
  rw [he]
  refine ⟨hs.integrable_comp_of_integrable (hK.moment m), ?_⟩
  have h1 := integral_map (μ := (shade E ν).toMeasure) hs.measurable.aemeasurable
    (f := fun η => K 0 η ^ m) (by
      rw [hs.map_eq]
      exact ((hK.measurable 0).pow_const m).aestronglyMeasurable)
  rw [hs.map_eq] at h1
  exact h1.symm

/-- Averages over a macroscopic box from a bound of the natural size. -/
theorem macro_le {m : ℕ} {s c κ : ℝ} (hR : 1 ≤ R) (hκ : 0 ≤ κ)
    (h : s ≤ c * (R:ℝ) ^ 3 + (box (m * R)).card * κ) :
    s / (R:ℝ) ^ 3 ≤ c + (2 * m + 1) ^ 3 * κ := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  rw [div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (card_macro_le m hR) hκ
  linarith only [h, h1]

theorem eventually_macro (m : ℕ) : ∀ᶠ R : ℕ in atTop, box (m * R) ⊆ box (2 * extent R) := by
  filter_upwards [eventually_mul_le_extent m] with R hR x hx
  have h1 : m * R ≤ extent R := by exact_mod_cast hR
  refine mem_box.mpr fun i => (mem_box.mp hx i).trans ?_
  exact_mod_cast (by omega : m * R ≤ 2 * extent R)

/-- The rotations of the actual spins, for one width of the band. -/
theorem budget_blend (hCD : 0 ≤ CD) (hε : 0 < ε)
    (ht : ∀ (S : Finset Site) (F : SpinConfiguration N → ℝ), Continuous F →
      DependsOn F ((S : Set Site)ᶜ) → IsLoose ν CD S F (Δ F S))
    (hw : ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    (hj : ∀ᶠ R : ℕ in atTop, ∀ (W : Finset Site → ℝ) (ω : ℝ),
        (∀ S T, inner (extent R) (inset ε R) ⊆ S → S ⊆ T → T ⊆ outer (extent R) → W S ≤ W T) →
        W (outer (extent R)) - W (inner (extent R) (inset ε R)) ≤ ω →
        ∀ j : ℕ, (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ) →
          ∑ x ∈ box (2 * extent R), jump (extent R) (w ε R) W x (2 * 2 ^ j) ^ 2 ≤
            CJ * (2 ^ j) ^ p * ω / (ε * R) ^ 2)
    (hF : ∀ᶠ R in atTop, IsGood ν (F R) Cf ε R) :
    Budget ν (3/2) 0 fun R => blend (extent R) (w ε R) (Δ (F R)) := by
  intro m
  let c := CD * (CJ * Cf / ε)
  refine ⟨c + (2 * m + 1) ^ 3 * 1, ?_⟩
  filter_upwards [hw, hj, hF, eventually_macro m, eventually_ge_atTop 1] with R hmix hjump hgood hsub hR
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hset := hgood.setting ht hmix
  have hc (x : Site) : Continuous (blend (extent R) (w ε R) (Δ (F R)) x) := by
    have e : blend (extent R) (w ε R) (Δ (F R)) x = fun σ => ∑ S ∈ live (extent R) (w ε R),
        w ε R S * Δ (F R) S x σ := funext fun σ => sum_live _ _ fun S => Δ (F R) S x σ
    rw [e]
    exact continuous_finsetSum _ fun S hS => continuous_const.mul
      ((hset.loose S (hset.live_subset hS)).continuous x)
  refine ⟨fun x _ => (hc x).memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  rw [Real.rpow_zero, mul_one]
  refine macro_le hR zero_le_one (average_le (μ := ν.toMeasure) (k := fun _ _ => 1) hR _
    (fun _ _ => le_rfl) (fun x _ => ?_) (fun _ => by simp) (fun _ => by simp) ?_)
  · simp only [div_one]
    exact ((hc x).memLp_of_hasCompactSupport (.of_compactSpace _)).integrable_sq
  simp only [div_one]
  have h1 := hgood.jumps_le (w := w) hjump hε hR (j := 0) (by
    rw [pow_zero]
    exact Real.one_le_rpow (by exact_mod_cast hR) (by norm_num))
  calc _ ≤ ∑ x ∈ box (2 * extent R), ∫ σ, blend (extent R) (w ε R) (Δ (F R)) x σ ^ 2 ∂ν.toMeasure :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => integral_nonneg fun σ => sq_nonneg _
    _ ≤ ∑ x ∈ box (2 * extent R), CD * jump (extent R) (w ε R) (fun T => gain ν (F R) T) x
          (2 * 2 ^ 0) ^ 2 := Finset.sum_le_sum fun x _ => hset.integral_blend_sq_le hCD x
    _ ≤ CD * (CJ * Cf / (ε * R ^ 2) * (2 ^ 0) ^ p) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h1 hCD
    _ = c / (R:ℝ) ^ 2 := by
        rw [pow_zero, one_pow, mul_one]
        simp only [c]
        field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
