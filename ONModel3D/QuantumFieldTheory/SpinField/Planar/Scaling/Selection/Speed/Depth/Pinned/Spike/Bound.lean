module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Kept
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mean of the product of two kept readings in the full state. It is at
most its part on a rare event outside, plus terms that are small when the
threshold is large. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (freeCube)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m L l k : ℕ} {ε δ : ℝ}

theorem cells_apart {m : ℕ} {u v : Site} (h : ∃ j, 512 < |u j - v j|) :
    16 * ((32*(2*m+1) : ℕ):ℝ) < dist (cellAt m u) (cellAt m v) := by
  obtain ⟨j,hj⟩ := h
  refine lt_of_lt_of_le ?_ (dist_le_pi_dist _ _ j)
  rw [cellAt_apply,cellAt_apply,Int.dist_eq]
  have h₁ : (513:ℝ) ≤ |(u j:ℝ) - v j| := by exact_mod_cast (show (513:ℤ) ≤ |u j - v j| by omega)
  have h₂ : (0:ℝ) < 2*m+1 := by positivity
  push_cast
  rw [← mul_sub,abs_mul,abs_of_pos h₂]
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₁ h₂.le]

theorem level_power (ν : ProbabilityMeasure Ω) (m k : ℕ) : Local (32*(2*m+1)) fun σ => |level ν m σ|^k := by
  have h := (level_local ν m).mono (Nat.mul_le_mul_right (2*m+1) (show 5 ≤ 32 by norm_num))
  obtain ⟨K,hK⟩ := h.bounded.2
  exact ⟨⟨h.bounded.1.abs.pow_const k,K^k,fun σ => by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK σ) k⟩,fun σ τ he => congrArg (|·|^k) (h.reads he)⟩

open scoped Classical in
@[expose] noncomputable def large (ν : ProbabilityMeasure Ω) (m : ℕ) (H : ℝ) (σ : Ω) : ℝ := if H < |level ν m σ| then 1 else 0

theorem large_local (ν : ProbabilityMeasure Ω) (m : ℕ) (H : ℝ) : Local (32*(2*m+1)) (large ν m H) := by
  have h := (level_local ν m).mono (Nat.mul_le_mul_right (2*m+1) (show 5 ≤ 32 by norm_num))
  refine ⟨⟨Measurable.ite (measurableSet_lt measurable_const h.bounded.1.abs) measurable_const measurable_const,1,fun σ => ?_⟩,
    fun σ τ he => by simp only [large,h.reads he]⟩
  unfold large
  split <;> norm_num

theorem local_integrable {r : ℕ} {X : Ω → ℝ} (h : Local r X) (μ : ProbabilityMeasure Ω) : Integrable X μ.toMeasure := by
  obtain ⟨K,hK⟩ := h.bounded.2
  exact Integrable.of_bound h.bounded.1.aestronglyMeasurable K (.of_forall hK)

theorem large_mean (ν : ProbabilityMeasure Ω) (m : ℕ) {H D : ℝ} (hH : 0 < H)
    (hm : (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k) :
    (∫ σ, |large ν m H σ| ∂(freeCube (32*(2*m+1))).toMeasure) ≤ (D/H)^k := by
  have hi := local_integrable (level_power ν m k) (freeCube (32*(2*m+1)))
  have h : (∫ σ, |large ν m H σ| ∂(freeCube (32*(2*m+1))).toMeasure) ≤
      ∫ σ, (H^k)⁻¹ * |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure := by
    refine integral_mono_of_nonneg (.of_forall fun σ => abs_nonneg _) (hi.const_mul _) (.of_forall fun σ => ?_)
    change |large ν m H σ| ≤ (H^k)⁻¹ * |level ν m σ|^k
    unfold large
    split
    · next h =>
      rw [abs_one,← div_eq_inv_mul,one_le_div (by positivity)]
      exact pow_le_pow_left₀ hH.le h.le k
    · rw [abs_zero]
      positivity
  refine h.trans ?_
  rw [integral_const_mul,div_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

open scoped Classical in
theorem kept_bound : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν → ∀ (m L l k : ℕ) (y : Site),
    512 ≤ L → L ≤ l → around y L ⊆ box l → Disjoint (box L) (around y L) → (∃ j, 512 < |y j|) → ∀ T D ε δ : ℝ, 0 < T → 0 < D → 0 < ε →
      |δ| = 1 → ∀ (U E : Ω → ℝ) (A : ℝ), (∀ σ, near ν m l σ = U σ + E σ) → Measurable U → Integrable (fun σ => |E σ|^(2*k)) ν.toMeasure →
      (∫ σ, |E σ|^(2*k) ∂ν.toMeasure) ≤ A → (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k →
      (∫ σ, kept ν m L k (T*D) ε δ σ * kept ν m L k (T*D) ε δ (StatisticalMechanics.shift (cellAt m y) σ) ∂ν.toMeasure) ≤
        (∫ σ in {σ | ε*(T*D)/4 < |U σ|}, kept ν m L k (T*D) ε δ σ * kept ν m L k (T*D) ε δ (StatisticalMechanics.shift (cellAt m y) σ) ∂ν.toMeasure) +
        (box l).card * (C^3 * ((D^k)^2 * (4*(box l).card/(ε*T))^k)) + (4/ε)^(2*k) * A := by
  obtain ⟨C,hC,hc⟩ := product_state
  refine ⟨C,hC,fun ν hν m L l k y hL hLl hy hd hfar T D ε δ hT hD hε hδ U E A hU hUm hEi hE hm => ?_⟩
  let n : ℝ := (box l).card
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_iff.mpr fun i => by simp⟩)
  let K (σ : Ω) := kept ν m L k (T*D) ε δ σ * kept ν m L k (T*D) ε δ (StatisticalMechanics.shift (cellAt m y) σ)
  let w₀ := ε*(T*D)/(4*n)
  have hw₀ : 0 < w₀ := by positivity
  let G (u : Site) (σ : Ω) := |level ν m σ|^k * |item ν m y σ|^k * if w₀ < |item ν m u σ| then (1:ℝ) else 0
  have k₁ := kept_local ν m L k (T*D) ε δ
  have hKm : Measurable K := k₁.bounded.1.mul (k₁.bounded.1.comp (continuous_shift _).measurable)
  obtain ⟨B,hB⟩ := k₁.bounded.2
  have hKi : Integrable K ν.toMeasure := Integrable.of_bound hKm.aestronglyMeasurable (B*B) (.of_forall fun σ => by
    rw [norm_mul]
    exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB σ)))
  have hset : MeasurableSet {σ | ε*(T*D)/4 < |U σ|} := measurableSet_lt measurable_const hUm.abs
  have hGe (u : Site) (σ : Ω) : G u σ = |level ν m (StatisticalMechanics.shift (cellAt m 0) σ)|^k *
      |level ν m (StatisticalMechanics.shift (cellAt m y) σ)|^k * large ν m w₀ (StatisticalMechanics.shift (cellAt m u) σ) := by
    change |level ν m σ|^k * _ * _ = |item ν m 0 σ|^k * _ * _
    rw [item_zero]
    rfl
  have hGm (u : Site) : Measurable (G u) := by
    simp only [funext (hGe u)]
    have h₁ := (level_power ν m k).bounded.1
    exact ((h₁.comp (continuous_shift _).measurable).mul (h₁.comp (continuous_shift _).measurable)).mul
      ((large_local ν m w₀).bounded.1.comp (continuous_shift _).measurable)
  obtain ⟨V,hV⟩ := (level_power ν m k).bounded.2
  have hGi (u : Site) : Integrable (G u) ν.toMeasure := Integrable.of_bound (hGm u).aestronglyMeasurable (V*V*1) (.of_forall fun σ => by
    rw [hGe,norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul (hV _) (hV _) (abs_nonneg _) ((abs_nonneg _).trans (hV σ))) ?_ (norm_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans (hV σ)) ((abs_nonneg _).trans (hV σ)))
    unfold large
    split <;> simp)
  have hG (u : Site) (hu : u ∈ box l \ (box L ∪ around y L)) : (∫ σ, G u σ ∂ν.toMeasure) ≤ C^3 * ((D^k)^2 * (4*n/(ε*T))^k) := by
    obtain ⟨_,hu⟩ := mem_sdiff.mp hu
    rw [mem_union,not_or,mem_box_iff,mem_around] at hu
    have h0 : ∃ j, 512 < |u j - (0:Site) j| := by
      obtain ⟨j,hj⟩ := not_forall.mp hu.1
      exact ⟨j,by rw [Pi.zero_apply,sub_zero,lt_abs]; omega⟩
    have hy' : ∃ j, 512 < |u j - y j| := by
      obtain ⟨j,hj⟩ := not_forall.mp hu.2
      exact ⟨j,by rw [lt_abs]; omega⟩
    have h1 : ∃ j, 512 < |y j - (0:Site) j| := hfar.imp fun j hj => by rwa [Pi.zero_apply,sub_zero]
    have ha : Stress.Fixed.Construction.Apart ![cellAt m 0,cellAt m y,cellAt m u] (32*(2*m+1)) := by
      intro i j hij
      have e₁ := cells_apart (m := m) h0
      have e₂ := cells_apart (m := m) hy'
      have e₃ := cells_apart (m := m) h1
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact e₁ | exact e₂ | exact e₃ |
        (rw [dist_comm]; first | exact e₁ | exact e₂ | exact e₃)
    have h := hc ν hν 3 (32*(2*m+1)) (by omega) _ ha ![fun σ => |level ν m σ|^k,fun σ => |level ν m σ|^k,large ν m w₀]
      (fun i => by fin_cases i; exacts [level_power ν m k,level_power ν m k,large_local ν m w₀])
    simp only [Fin.prod_univ_three] at h
    have hp (σ : Ω) : G u σ = |(|level ν m (StatisticalMechanics.shift (cellAt m 0) σ)|^k)| *
        |(|level ν m (StatisticalMechanics.shift (cellAt m y) σ)|^k)| * |large ν m w₀ (StatisticalMechanics.shift (cellAt m u) σ)| := by
      have hl : 0 ≤ large ν m w₀ (StatisticalMechanics.shift (cellAt m u) σ) := by unfold large; split <;> norm_num
      rw [hGe,abs_of_nonneg (by positivity : 0 ≤ |level ν m (StatisticalMechanics.shift (cellAt m 0) σ)|^k),
        abs_of_nonneg (by positivity : 0 ≤ |level ν m (StatisticalMechanics.shift (cellAt m y) σ)|^k),abs_of_nonneg hl]
    simp only [hp]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have q₁ : (∫ σ, |(|level ν m σ|^k)| ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k := by
      refine le_of_eq_of_le (integral_congr_ae (.of_forall fun σ => ?_)) hm
      exact abs_of_nonneg (by positivity)
    have q₂ := large_mean (k := k) ν m hw₀ hm
    have q₃ : D/w₀ = 4*n/(ε*T) := by simp only [w₀]; field_simp
    rw [q₃] at q₂
    have q₀ {f : Ω → ℝ} : 0 ≤ ∫ σ, |f σ| ∂(freeCube (32*(2*m+1))).toMeasure := integral_nonneg fun _ => abs_nonneg _
    rw [sq]
    exact mul_le_mul (mul_le_mul q₁ q₁ q₀ (by positivity)) q₂ q₀ (by positivity)
  have hI : Integrable (fun σ => if ε*(T*D)/4 < |U σ| then K σ else 0) ν.toMeasure := hKi.indicator hset
  have hE' : Integrable (fun σ => (4*|E σ|/ε)^(2*k)) ν.toMeasure := by
    have : (fun σ => (4*|E σ|/ε)^(2*k)) = fun σ => (4/ε)^(2*k) * |E σ|^(2*k) := funext fun σ => by rw [← mul_pow]; ring
    rw [this]
    exact hEi.const_mul _
  have hGs := integrable_finsetSum (box l \ (box L ∪ around y L)) fun u _ => hGi u
  refine (integral_mono hKi ((hI.add hGs).add hE') (pointwise hLl hy hd (mul_pos hT hD) hε hδ hU)).trans ?_
  rw [integral_add' (hI.add hGs) hE',integral_add' hI hGs,integral_finsetSum _ fun u _ => hGi u]
  refine add_le_add (add_le_add (le_of_eq (integral_indicator hset)) ?_) ?_
  · refine (sum_le_sum hG).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_le_card sdiff_subset
  · have : (fun σ => (4*|E σ|/ε)^(2*k)) = fun σ => (4/ε)^(2*k) * |E σ|^(2*k) := funext fun σ => by rw [← mul_pow]; ring
    rw [this,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hE (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
