module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final bound for the large values of a smooth sum, with the free
boxes of the small and of the large cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (smooth reading)
open Recovery.Layer.Band (Tree.combine)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {k : ℕ}

/-- Free law of the box used for a cell of width 2m+1. -/
@[expose] noncomputable def cellLaw (m : ℕ) : ProbabilityMeasure Ω := volumeLaw betaChi (box (128*(2*m+1))) 0 (exterior 0)

theorem cellLaw_eq (m : ℕ) : cellLaw m = freeCube (32*(2*m+1)) := by
  rw [cellLaw,freeCube,show 4*(32*(2*m+1)) = 128*(2*m+1) by ring]

theorem combine_width (n m : ℕ) : 2*Tree.combine n m+1 = (2*n+1)*(2*m+1) := by
  simp only [Tree.combine,width]
  ring

theorem spike (hν : IsFreeBoundaryState betaChi ν) (hs : Sealed ν) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ m : ℕ in atTop, ∀ D : ℝ, T ≤ D →
      (∫ σ, |reading m σ - ∫ τ, reading m τ ∂ν.toMeasure|^k ∂(cellLaw m).toMeasure) ≤ D^k →
        (∫ σ in {σ | T*D < |smooth n m σ - ∫ τ, smooth n m τ ∂ν.toMeasure|}, |smooth n m σ - ∫ τ, smooth n m τ ∂ν.toMeasure|^k
          ∂(cellLaw (Tree.combine n m)).toMeasure) ≤ C * ((2*n+1:ℝ)^3 * ((2*n+1:ℝ)^k)⁻¹ * D^k) := by
  obtain ⟨C,hC,h⟩ := share_mean hν hs hk
  refine ⟨1+64*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1024] with n hn
  obtain ⟨T,hT,hm⟩ := h n hn
  let N : ℝ := 2*n+1
  let P : ℝ := (box (4*n)).card
  have hN : 0 < N := by positivity
  have hN₁ : 1 ≤ N := by simp only [N]; linarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hP : 0 < P := Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_iff.mpr fun i => by simp⟩)
  have hP' : P ≤ 64*N^3 := by
    have : P = (8*(n:ℝ)+1)^3 := by simp only [P,box_card]; push_cast; ring
    rw [this,show 64*N^3 = (4*N)^3 by ring]
    exact pow_le_pow_left₀ (by positivity) (by simp only [N]; linarith only []) 3
  let V := P*(P*(P^k*(C*(N*P)^k)))*N^k
  have hV : 0 < V := by positivity
  let T₁ := max T (max 1 V)
  have h₁ : T ≤ T₁ := le_max_left _ _
  have h₂ : 1 ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : V ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hT₁ : 0 < T₁ := zero_lt_one.trans_le h₂
  have hfirst : P*(P*(P^k*(C*((N*P)/T₁)^k))) ≤ N^3*(N^k)⁻¹ := by
    have e₁ : ((N*P)/T₁)^k ≤ (N*P)^k/T₁ := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) hT₁ (le_self_pow₀ h₂ (by omega))
    have e₂ : P*(P*(P^k*(C*((N*P)/T₁)^k))) ≤ P*(P*(P^k*(C*((N*P)^k/T₁)))) := by gcongr
    have e₃ : P*(P*(P^k*(C*((N*P)^k/T₁)))) = V/T₁*(N^k)⁻¹ := by
      simp only [V]
      field_simp
    have e₄ : V/T₁ ≤ N^3 := ((div_le_one hT₁).mpr h₃).trans (one_le_pow₀ hN₁)
    exact e₂.trans (e₃.trans_le (mul_le_mul_of_nonneg_right e₄ (by positivity)))
  refine ⟨max T (P*T₁),lt_max_of_lt_left hT,?_⟩
  filter_upwards [hm T₁ h₁] with m hm D hD hd
  have hD' : T ≤ D := (le_max_left _ _).trans hD
  have hD₀ : 0 < D := hT.trans_le hD'
  rw [cellLaw_eq] at hd
  let W (σ : Ω) := ∑ e ∈ box (4*n), weight n e * item ν m e σ
  let π := freeCube (32*((2*n+1)*(2*m+1)))
  have hπ : cellLaw (Tree.combine n m) = π := by rw [cellLaw_eq,combine_width]
  have hW (σ : Ω) : smooth n m σ - (∫ τ, smooth n m τ ∂ν.toMeasure) = W σ := smooth_sum hν n m σ
  have hWm : Measurable W := Finset.measurable_fun_sum _ fun e he => (item_local ν m he).bounded.1.const_mul _
  have hset : MeasurableSet {σ | max T (P*T₁)*D < |W σ|} := measurableSet_lt measurable_const hWm.abs
  simp only [hW,hπ]
  have hb := fun e he => hm D hD' hd e he
  have hSi : Integrable (fun σ => ∑ e ∈ box (4*n), share ν n m 512 k (T₁*D) e σ) π.toMeasure := integrable_finsetSum _ fun e he => (hb e he).1
  have hle : (∫ σ in {σ | max T (P*T₁)*D < |W σ|}, |W σ|^k ∂π.toMeasure) ≤ ∫ σ, ∑ e ∈ box (4*n), share ν n m 512 k (T₁*D) e σ ∂π.toMeasure := by
    rw [← integral_indicator hset]
    refine integral_mono_of_nonneg (.of_forall fun σ => Set.indicator_nonneg (fun _ _ => by positivity) σ) hSi (.of_forall fun σ => ?_)
    by_cases hσ : max T (P*T₁)*D < |W σ|
    · refine (Set.indicator_of_mem (show σ ∈ {σ | max T (P*T₁)*D < |W σ|} from hσ) _).trans_le ?_
      refine cover (by omega) (mul_pos hT₁ hD₀) σ (lt_of_le_of_lt ?_ hσ)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD₀.le
    · refine (Set.indicator_of_notMem (show σ ∉ {σ | max T (P*T₁)*D < |W σ|} from hσ) _).trans_le ?_
      exact sum_nonneg fun e _ => share_nonneg e σ
  refine hle.trans ?_
  rw [integral_finsetSum _ fun e he => (hb e he).1]
  refine (sum_le_sum fun e he => (hb e he).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  change P*(P*(P^k*(C*((N*P)/T₁)^k*D^k)) + C*((N^k)⁻¹*D^k)) ≤ (1+64*C)*(N^3*(N^k)⁻¹*D^k)
  have g₁ := mul_le_mul_of_nonneg_right hfirst (by positivity : 0 ≤ D^k)
  have g₂ := mul_le_mul_of_nonneg_right hP' (by positivity : 0 ≤ C*((N^k)⁻¹*D^k))
  have g₃ : P*(P*(P^k*(C*((N*P)/T₁)^k*D^k)) + C*((N^k)⁻¹*D^k)) =
      P*(P*(P^k*(C*((N*P)/T₁)^k)))*D^k + P*(C*((N^k)⁻¹*D^k)) := by ring
  have g₄ : (1+64*C)*(N^3*(N^k)⁻¹*D^k) = N^3*(N^k)⁻¹*D^k + 64*N^3*(C*((N^k)⁻¹*D^k)) := by ring
  rw [g₃,g₄]
  exact add_le_add g₁ g₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
