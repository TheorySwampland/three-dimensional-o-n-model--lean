module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import ONModel3D.StatisticalMechanics.BondTransform
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A continuous weight on the sphere which is supported by the spins whose
coordinates are all bounded away from zero. Fresh values drawn with this weight
have large radii in every plane, research/critical-state/work/moderate.md,
section 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped ComplexConjugate

variable {N : ℕ+}

def safe (s : Spin N) : ℝ := ∏ k, max (s.val k ^ 2 - 1 / (2 * N)) 0

theorem continuous_safe : Continuous (safe (N := N)) := by
  refine continuous_finsetProd _ fun k _ => (Continuous.sub ?_ continuous_const).max continuous_const
  exact ((EuclideanSpace.proj k).continuous.comp continuous_subtypeVal).pow 2

theorem safe_nonneg (s : Spin N) : 0 ≤ safe s := Finset.prod_nonneg fun _ _ => le_max_right _ _

theorem sum_sq (s : Spin N) : ∑ k, s.val k ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq s.val
  rw [← h, norm_eq_of_mem_sphere, one_pow]

theorem coordinate_sq_le (s : Spin N) (k : Fin N) : s.val k ^ 2 ≤ 1 := by
  exact (Finset.single_le_sum (f := fun k => s.val k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)).trans_eq (sum_sq s)

theorem safe_le_one (s : Spin N) : safe s ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => le_max_right _ _) fun k _ => max_le
    ((sub_le_self _ (by positivity)).trans (coordinate_sq_le s k)) zero_le_one

theorem le_of_safe {s : Spin N} (hs : 0 < safe s) (k : Fin N) : 1 / (2 * N) ≤ s.val k ^ 2 := by
  by_contra h
  refine hs.ne' (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
  exact max_eq_right (sub_nonpos.mpr (not_le.mp h).le)

/-- The mass of the safe weight. -/
def room (N : ℕ+) : ℝ := ∫ s : Spin N, safe s ∂sphereLaw N

theorem room_pos (N : ℕ+) : 0 < room N := by
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  let x : SpinSpace N := WithLp.toLp 2 fun _ => 1 / √(N:ℝ)
  have hx : ‖x‖ = 1 := by
    have h : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [x, div_pow, one_pow, Real.sq_sqrt hN.le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hN.ne'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  let s : Spin N := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hs : 0 < safe s := Finset.prod_pos fun k _ => by
    refine lt_max_of_lt_left (sub_pos.mpr ?_)
    change _ < (1 / √(N:ℝ)) ^ 2
    rw [div_pow, one_pow, Real.sq_sqrt hN.le]
    exact one_div_lt_one_div_of_lt hN (by linarith only [hN])
  exact continuous_safe.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
    safe_nonneg hs.ne'

theorem room_le_one (N : ℕ+) : room N ≤ 1 := by
  have h : room N ≤ ∫ _s : Spin N, (1:ℝ) ∂sphereLaw N := integral_mono
    (continuous_safe.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _) safe_le_one
  simpa using h

variable {I : Type} [Fintype I] [DecidableEq I]

theorem integral_safe (S : Finset I) :
    (∫ y : I → Spin N, ∏ i ∈ S, safe (y i) ∂prior I N) = room N ^ S.card := by
  have h (y : I → Spin N) : ∏ i ∈ S, safe (y i) = ∏ i, (if i ∈ S then safe (y i) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h]
  have h2 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : I => sphereLaw N)
    (fun i s => if i ∈ S then safe s else 1)
  refine h2.trans ?_
  have h3 (i : I) : (∫ s : Spin N, (if i ∈ S then safe s else 1) ∂sphereLaw N) =
      if i ∈ S then room N else 1 := by
    split
    · rfl
    · simp
  simp only [h3]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
