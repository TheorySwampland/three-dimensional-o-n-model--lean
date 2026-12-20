module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.BalanceBasic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Enlarge
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalZero

/-! A multiplier can be moved between the two slots of a local form.
Centering it leaves a fourth-order error on each enlarged tile. The
finite partition on the support of the first test then costs only three
inverse powers of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {T : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ} {U : Set (Point 2)}

private theorem LocalForm.exists_balance_error (h : LocalForm T U) (ψ v f g : RealTest)
    (hout : ∀ x, 2 < ‖x‖ → ψ x = 0)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ k : Site,
      |T (testMul (tile ψ ε hε k) (testMul v f)) g -
        T (testMul (tile ψ ε hε k) f) (testMul v g)| ≤ C * ε^4 := by
  obtain ⟨D,hD,HD⟩ := h.bound
  obtain ⟨M,hM,HM⟩ := exists_laplace_tile_bound ψ f
  obtain ⟨A,hA,HA⟩ := exists_laplace_tile_sub_bound ψ v f hout
  obtain ⟨L,hL,HL⟩ := exists_cutoff_sub_bound v g
  refine ⟨D * 4^5 * L * (A + 4 * M), by positivity, fun ε hε he k => ?_⟩
  let x := latticePoint ε k
  let χ := enlarge ε hε k
  let u := tile ψ ε hε k
  have hr : 0 < 4 * ε := by positivity
  have hχ (p : RealTest) (y : Point 2) (hy : 4 * ε < ‖y-x‖) : testMul χ p y = 0 := by
    rw [testMul_apply, enlarge_zero hε k y hy, zero_mul]
  have hu (p : RealTest) (y : Point 2) (hy : 4 * ε < ‖y-x‖) : testMul u p y = 0 := by
    by_contra hn
    have hs := tsupport_tile_subset hout hε k
      (tsupport_testMul_left u p (subset_tsupport (⇑(testMul u p)) hn))
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    change ‖y-x‖ ≤ 2 * ε at hs
    linarith
  rw [h.center_difference u χ v f g (v x) hf hg hfu hgu
    (tsupport_sub_testMul χ) (disjoint_tile_sub_enlarge hout hε k)]
  have hl := HL x (4 * ε) hr χ (enlarge_mem ε hε k) (enlarge_zero hε k)
  have h₁ := HD x (4 * ε) (A / ε) L hr (by positivity) hL.le
    (testMul u (testMul v f - v x • f)) (testMul χ g) (HA ε hε he k)
    (fun y => (hl y).1) (hu _) (hχ _)
  have h₂ := HD x (4 * ε) (M / ε^2) (L * (4 * ε)) hr (by positivity) (by positivity)
    (testMul u f) (testMul χ (testMul v g - v x • g)) (HM ε hε he k)
    (fun y => (hl y).2) (hu _) (hχ _)
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  field_simp

theorem LocalForm.balance (h : LocalForm T U) (v f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U) :
    T (testMul v f) g = T f (testMul v g) := by
  obtain ⟨ψ,_,_,hout,hs⟩ := exists_partition_bump
  obtain ⟨W,_,hw⟩ := exists_tile_window ψ hout hs hf.isCompact
  obtain ⟨C,hC,H⟩ := h.exists_balance_error ψ v f g hout hf hg hfu hgu
  have ht : Tendsto (fun ε : ℝ => W * C * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => W * C * ε) := continuous_const.mul continuous_id
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 0 (mul_zero _))
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hε he
  obtain ⟨S,hcard,hS⟩ := hw ε hε (le_of_lt he)
  have hsum (p q : RealTest) (hp : tsupport (⇑p) ⊆ tsupport (⇑f)) :
      T p q = ∑ k ∈ S, T (testMul (tile ψ ε hε k) p) q := by
    rw [← LinearMap.sum_apply, ← map_sum, sum_testMul_tile p (fun x hx => hS x (hp hx))]
  rw [hsum (testMul v f) g (tsupport_testMul_right v f),
    hsum f (testMul v g) (Set.Subset.refl _), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => H ε hε (le_of_lt he) k)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ = (S.card : ℝ) * ε^3 * C * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC.le) (le_of_lt hε)

/-- A cutoff equal to one on the second test support reads the form
from the product of the two tests. -/
theorem LocalForm.factor (h : LocalForm T U) (f g χ : RealTest)
    (hf : HasCompactSupport (⇑f)) (hχ : HasCompactSupport (⇑χ))
    (hfu : tsupport (⇑f) ⊆ U) (hχu : tsupport (⇑χ) ⊆ U)
    (he : ∀ x ∈ tsupport (⇑g), χ x = 1) :
    T f g = T (testMul f g) χ := by
  have hfg : testMul f g = testMul g f := by ext x; simp [mul_comm]
  have hg : testMul g χ = g := by
    ext x
    rw [testMul_apply]
    by_cases hx : g x = 0
    · rw [hx, zero_mul]
    · rw [he x (subset_tsupport (⇑g) hx), mul_one]
  rw [hfg, h.balance g f χ hf hχ hfu hχu, hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
