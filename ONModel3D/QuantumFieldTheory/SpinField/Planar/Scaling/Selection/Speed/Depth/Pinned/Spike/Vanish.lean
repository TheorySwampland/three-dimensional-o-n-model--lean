module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Twice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mean product of two kept readings at a fixed distance vanishes
relative to the free moments, when the threshold and the cells grow. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (freeCube)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m L k : ℕ} {ε : ℝ}

/-- Mean product of the kept reading of a cell and of its partner. -/
@[expose] noncomputable def twin (ν : ProbabilityMeasure Ω) (m L k A : ℕ) (H ε δ : ℝ) (σ : Ω) : ℝ :=
  kept ν m L k H ε δ σ * kept ν m L k H ε δ (StatisticalMechanics.shift (cellAt m (partner A)) σ)

theorem twin_nonneg {A : ℕ} {H δ : ℝ} (σ : Ω) : 0 ≤ twin ν m L k A H ε δ σ := mul_nonneg (kept_nonneg _) (kept_nonneg _)

theorem twin_local (ν : ProbabilityMeasure Ω) (m L k A : ℕ) (H ε δ : ℝ) : Local ((2*A+L+64)*(2*m+1)) (twin ν m L k A H ε δ) := by
  refine ((kept_local ν m L k H ε δ).mono (Nat.mul_le_mul_right _ (by omega))).mul
    (((kept_local ν m L k H ε δ).shift (partner_in m A)).mono ?_)
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem partner_far {A : ℕ} (hA : L+257 ≤ A) : ∃ j, 512 < |partner A j| :=
  ⟨2,by rw [partner,Pi.single_eq_same,lt_abs]; omega⟩

/-- The mean of the product in the free cube around both cells. -/
theorem twin_free : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure Ω) (m L k A : ℕ) (H ε δ B : ℝ), L+257 ≤ A →
    (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ B →
      (∫ σ, twin ν m L k A H ε δ σ ∂(freeCube ((2*A+L+64)*(2*m+1))).toMeasure) ≤ C * B^2 := by
  obtain ⟨C,hC,h⟩ := product_cube
  refine ⟨C^2,by positivity,fun ν m L k A H ε δ B hA hB => ?_⟩
  have hp := level_power ν m k
  have hin : cellAt m (partner A) ∈ box ((2*A+L+64)*(2*m+1)) :=
    Critical.Cut.box_subset (Nat.mul_le_mul_right _ (by omega)) (partner_in m A)
  have h0 : cellAt m 0 ∈ box ((2*A+L+64)*(2*m+1)) := mem_box_iff.mpr fun j => by
    rw [cellAt_apply,Pi.zero_apply,mul_zero]
    constructor <;> omega
  have ha : Stress.Fixed.Construction.Apart ![cellAt m 0,cellAt m (partner A)] (32*(2*m+1)) := by
    have e : 16 * ((32*(2*m+1) : ℕ):ℝ) < dist (cellAt m (partner A)) (cellAt m 0) :=
      cells_apart ((partner_far hA).imp fun j hj => by rwa [Pi.zero_apply,sub_zero])
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact e | (rw [dist_comm]; exact e)
  have h₁ := h ((2*A+L+64)*(2*m+1)) 2 (32*(2*m+1)) (by omega) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) _ ha
    (fun i => by fin_cases i; exacts [h0,hin]) ![fun σ => |level ν m σ|^k,fun σ => |level ν m σ|^k]
    (fun i => by fin_cases i; exacts [hp,hp])
  simp only [Fin.prod_univ_two] at h₁
  have hs : (∫ σ, |(|level ν m σ|^k)| ∂(freeCube (32*(2*m+1))).toMeasure) ≤ B :=
    le_of_eq_of_le (integral_congr_ae (.of_forall fun σ => abs_of_nonneg (by positivity))) hB
  have h₀ : 0 ≤ ∫ σ, |(|level ν m σ|^k)| ∂(freeCube (32*(2*m+1))).toMeasure := integral_nonneg fun _ => abs_nonneg _
  have hi : Integrable (fun σ => |(|level ν m (StatisticalMechanics.shift (cellAt m 0) σ)|^k)| *
      |(|level ν m (StatisticalMechanics.shift (cellAt m (partner A)) σ)|^k)|) (freeCube ((2*A+L+64)*(2*m+1))).toMeasure := by
    have hq := ((hp.shift h0).mono (Nat.le_add_right _ ((2*A+L+64)*(2*m+1)))).mul ((hp.shift hin).mono (Nat.le_add_right _ ((2*A+L+64)*(2*m+1))))
    refine (local_integrable hq _).congr (.of_forall fun σ => ?_)
    change _ = |(|level ν m (StatisticalMechanics.shift (cellAt m 0) σ)|^k)| * |(|level ν m (StatisticalMechanics.shift (cellAt m (partner A)) σ)|^k)|
    rw [abs_of_nonneg (by positivity : 0 ≤ |level ν m (StatisticalMechanics.shift (cellAt m 0) σ)|^k),
      abs_of_nonneg (by positivity : 0 ≤ |level ν m (StatisticalMechanics.shift (cellAt m (partner A)) σ)|^k)]
  refine (integral_mono_of_nonneg (.of_forall fun σ => twin_nonneg σ) hi (.of_forall fun σ => ?_)).trans (h₁.trans ?_)
  · have hz : level ν m (StatisticalMechanics.shift (cellAt m 0) σ) = level ν m σ := item_zero ν m σ
    change twin ν m L k A H ε δ σ ≤ |(|level ν m (StatisticalMechanics.shift (cellAt m 0) σ)|^k)| * _
    rw [hz]
    exact mul_le_mul ((kept_le _).trans (le_abs_self _)) ((kept_le _).trans (le_abs_self _)) (kept_nonneg _) (abs_nonneg _)
  · rw [sq B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs hs h₀ (h₀.trans hs)) (by positivity)

/-- The outer reading is large with small probability. -/
theorem outer_rare : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν → ∀ (m l k : ℕ), 1 ≤ k → ∀ (U E : Ω → ℝ) (B D T : ℝ),
    0 < T → 1 ≤ D → 0 < ε → (∀ σ, near ν m l σ = U σ + E σ) → Integrable E ν.toMeasure → (∫ σ, |E σ| ∂ν.toMeasure) ≤ B →
      (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k →
      ν.toMeasure.real {σ | ε*(T*D)/4 < |U σ|} ≤ ((box l).card*C+B)*(4/ε)/T := by
  obtain ⟨C,hC,h⟩ := level_first
  refine ⟨C*2,by positivity,fun ν hν m l k hk U E B D T hT hD hε hU hE hB hm => ?_⟩
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hN := local_integrable (near_local ν m l) ν
  have hUi : Integrable U ν.toMeasure := by
    have : U = fun σ => near ν m l σ - E σ := funext fun σ => by rw [hU]; ring
    rw [this]
    exact hN.sub hE
  have hB₀ : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans hB
  have h₁ : (∫ σ, |near ν m l σ| ∂ν.toMeasure) ≤ (box l).card * (C*(2*D)) := by
    have hi (u : Site) (hu : u ∈ box l) : Integrable (fun σ => |item ν m u σ|) ν.toMeasure := (local_integrable (item_local ν m hu) ν).abs
    refine (integral_mono hN.abs (integrable_finsetSum _ hi) fun σ => abs_sum_le_sum_abs _ _).trans ?_
    rw [integral_finsetSum _ hi]
    refine (sum_le_sum fun u _ => h ν hν m k hk u D hD₀ hm).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have h₂ : (∫ σ, |U σ| ∂ν.toMeasure) ≤ (box l).card * (C*(2*D)) + B := by
    refine (integral_mono hUi.abs (hN.abs.add hE.abs) fun σ => ?_).trans ((integral_add' hN.abs hE.abs).trans_le (add_le_add h₁ hB))
    have : U σ = near ν m l σ - E σ := by rw [hU]; ring
    rw [this]
    exact abs_sub _ _
  let w := ε*(T*D)/4
  have hw : 0 < w := by positivity
  have h₃ := mul_meas_ge_le_integral_of_nonneg (μ := ν.toMeasure) (.of_forall fun σ => abs_nonneg (U σ)) hUi.abs w
  have h₄ : ν.toMeasure.real {σ | w < |U σ|} ≤ ν.toMeasure.real {σ | w ≤ |U σ|} :=
    measureReal_mono fun σ (hσ : w < |U σ|) => show w ≤ |U σ| from hσ.le
  have h₅ := (mul_le_mul_of_nonneg_left h₄ hw.le).trans (h₃.trans h₂)
  have h₆ : (box l).card * (C*(2*D)) + B ≤ ((box l).card*(C*2)+B)*D := by nlinarith only [mul_le_mul_of_nonneg_left hD hB₀]
  rw [← le_div_iff₀' hw] at h₅
  refine h₅.trans ((div_le_div_of_nonneg_right h₆ hw.le).trans_eq ?_)
  simp only [w]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
