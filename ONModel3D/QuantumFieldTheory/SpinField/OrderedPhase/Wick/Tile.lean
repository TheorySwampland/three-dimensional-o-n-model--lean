module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Partition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Scaled translates of one partition function. For a compact set, a
single lattice box suffices to compute the partition sum throughout the
set, with a uniform bound on the number of sites times the cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

def tile (ψ : RealTest) (ε : ℝ) (hε : 0 < ε) (k : Site) : RealTest :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_pos.mpr hε).ne') :
      Point 2 ≃L[ℝ] Point 2) ψ).compSubConstCLM ℝ (latticePoint ε k)

theorem tile_apply (ψ : RealTest) (ε : ℝ) (hε : 0 < ε) (k : Site) (x : Point 2) :
    tile ψ ε hε k x = ψ (ε⁻¹ • (x - latticePoint ε k)) := rfl

variable {ψ : RealTest} {ε : ℝ}

theorem hasCompactSupport_tile (hψ : HasCompactSupport (⇑ψ)) (hε : 0 < ε) (k : Site) :
    HasCompactSupport (⇑(tile ψ ε hε k)) :=
  (hψ.comp_homeomorph (ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_pos.mpr hε).ne') :
    Point 2 ≃L[ℝ] Point 2).toHomeomorph).comp_homeomorph (Homeomorph.subRight (latticePoint ε k))

theorem tsupport_tile_subset (hout : ∀ x, 2 < ‖x‖ → ψ x = 0) (hε : 0 < ε) (k : Site) :
    tsupport (⇑(tile ψ ε hε k)) ⊆ Metric.closedBall (latticePoint ε k) (2*ε) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  by_contra! h
  apply hx
  rw [tile_apply]
  apply hout
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hε).le,inv_mul_eq_div]
  exact (lt_div_iff₀ hε).mpr h

theorem hasSum_tile (hs : ∀ x, HasSum (fun k : Site => ψ (x - latticePoint 1 k)) 1)
    (hε : 0 < ε) (x : Point 2) : HasSum (fun k : Site => tile ψ ε hε k x) 1 := by
  have hp (k : Site) : ε⁻¹ • latticePoint ε k = latticePoint 1 k := by
    funext i
    change ε⁻¹ * (ε * (k i : ℝ)) = 1 * (k i : ℝ)
    rw [inv_mul_cancel_left₀ hε.ne',one_mul]
  simpa only [tile_apply,smul_sub,hp] using hs (ε⁻¹ • x)

theorem exists_tile_window (ψ : RealTest) (hout : ∀ x, 2 < ‖x‖ → ψ x = 0)
    (hs : ∀ x, HasSum (fun k : Site => ψ (x - latticePoint 1 k)) 1)
    {K : Set (Point 2)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 → ∃ S : Finset Site,
      (S.card : ℝ) * ε^3 ≤ C ∧ ∀ x ∈ K, ∑ k ∈ S, tile ψ ε hε k x = 1 := by
  obtain ⟨M,hM,H⟩ := hk.isBounded.exists_pos_norm_le
  refine ⟨(2*(M+2)+3)^3,by positivity,?_⟩
  intro ε hε hε'
  let r := ⌈(M+2)/ε⌉₊
  refine ⟨box r,?_,?_⟩
  · have hr : (r : ℝ) < (M+2)/ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have ha := mul_lt_mul_of_pos_right hr hε
    rw [add_mul,div_mul_cancel₀ _ hε.ne',one_mul] at ha
    rw [Pressure.box_card]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [ha,hε']) _
  intro x hx
  rw [← (hasSum_tile hs hε x).tsum_eq]
  symm
  apply tsum_eq_sum
  intro k hk'
  by_contra h
  have hdist := tsupport_tile_subset hout hε k (subset_tsupport (⇑(tile ψ ε hε k)) h)
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] at hdist
  have hn : ‖latticePoint ε k‖ ≤ M + 2 := by
    linarith only [norm_le_norm_sub_add (latticePoint ε k) x,hdist,H x hx,hε']
  apply hk'
  apply (Pressure.box_mem_iff _ _).mpr
  intro i
  have hi := (norm_le_pi_norm (latticePoint ε k) i).trans hn
  rw [latticePoint,Real.norm_eq_abs,abs_mul,abs_of_pos hε] at hi
  have hi' : |(k i : ℝ)| ≤ (r : ℝ) := ((le_div_iff₀' hε).mpr hi).trans (Nat.le_ceil _)
  exact_mod_cast abs_le.mp hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
