module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Corner
import UniqueCFT.Conformal.Modular.Covariance
import UniqueCFT.Analysis.Modular.Limit.Projection

/-! Changing the chart and passing to the limit of four increasing
open regions both preserve equality of relative modular motions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open UniqueCFT.Modular ClosedSubmodule Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B C D A' B' C' D' : ClosedSubmodule ℝ E}
    {F : ℕ → ClosedSubmodule ℝ E} {U : E ≃ₗᵢ[ℂ] E}

def Standard (A : ClosedSubmodule ℝ E) : Prop :=
  ∃ S : StandardSubspace E, S.toClosedSubmodule = A

theorem Standard.transport (ha : Standard A) (h : ∀ x, x ∈ A ↔ U x ∈ B) :
    Standard B := by
  let W := U.toContinuousLinearEquiv.restrictScalars ℝ
  have he : A.mapEquiv W = B := by
    ext x
    obtain ⟨y, rfl⟩ := U.surjective x
    exact (mem_mapEquiv_iff' W A y).trans (h y)
  have hi : A.mulI.mapEquiv W = B.mulI := by
    ext x
    obtain ⟨y, rfl⟩ := U.surjective x
    refine (mem_mapEquiv_iff' W _ y).trans ?_
    change y ∈ A.mulI ↔ U y ∈ B.mulI
    rw [mem_mulI_iff, mem_mulI_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨U z, (h z).mp hz, map_smul _ _ _⟩
    · rintro ⟨z, hz, hy⟩
      obtain ⟨w, rfl⟩ := U.surjective z
      exact ⟨w, (h w).mpr hz, U.injective (hy.trans (map_smul _ _ _).symm)⟩
  obtain ⟨S, rfl⟩ := ha
  refine ⟨⟨B, ?_, ?_⟩, rfl⟩
  · rw [← hi, ← he, ← mapEquiv_inf_eq, S.IsSeparating, mapEquiv_bot_eq_bot]
  · rw [← hi, ← he, ← mapEquiv_sup_eq, S.IsCyclic, mapEquiv_top_eq_top]

variable [CompleteSpace E]

theorem evolution_covariant (ha : Standard A) (h : ∀ x, x ∈ A ↔ U x ∈ B)
    (t : ℝ) (x : E) : evolution B t (U x) = U (evolution A t x) := by
  obtain ⟨T, rfl⟩ := ha.transport h
  obtain ⟨S, rfl⟩ := ha
  rw [evolution_standard, evolution_standard]
  exact (motion_covariant (S := S) (T := T) h t x).symm

theorem Ratio.pull (hr : Ratio A' B' C' D') (ha : Standard A) (hb : Standard B)
    (hc : Standard C) (hd : Standard D)
    (ea : ∀ x, x ∈ A ↔ U x ∈ A') (eb : ∀ x, x ∈ B ↔ U x ∈ B')
    (ec : ∀ x, x ∈ C ↔ U x ∈ C') (ed : ∀ x, x ∈ D ↔ U x ∈ D') :
    Ratio A B C D := by
  intro t x
  have he := hr t (U x)
  rwa [evolution_covariant ha ea, evolution_covariant hb eb, evolution_covariant hc ec,
    evolution_covariant hd ed, U.inner_map_map, U.inner_map_map] at he

theorem Approximates.motion_limit (hf : Approximates F A) (h : ∀ n, F n ≤ A)
    (hs : ∀ n, Standard (F n)) (ha : Standard A) (t : ℝ) (x : E) :
    Tendsto (fun n => evolution (F n) t x) atTop (𝓝 (evolution A t x)) := by
  unfold Standard at hs
  choose S hS using hs
  obtain ⟨T, rfl⟩ := ha
  simp_rw [← hS, evolution_standard]
  apply StrongOp.motion_limit
  apply transform_limit
  · intro y hy
    obtain ⟨Y, hY, hy'⟩ := hf y hy
    exact innerLimit_of_tendsto hy' (Eventually.of_forall fun n => by rw [hS]; exact hY n)
  · intro y hy
    apply innerLimit_of_eventually
    refine Eventually.of_forall fun n => ?_
    rw [hS, mem_symplComp_iff]
    exact fun z hz => mem_symplComp_iff.mp hy z (h n hz)

theorem ratio_limit {P Q R T : ℕ → ClosedSubmodule ℝ E}
    (hr : ∀ n, Ratio (P n) (Q n) (R n) (T n))
    (hp : ∀ t x, Tendsto (fun n => evolution (P n) t x) atTop (𝓝 (evolution A t x)))
    (hq : ∀ t x, Tendsto (fun n => evolution (Q n) t x) atTop (𝓝 (evolution B t x)))
    (hu : ∀ t x, Tendsto (fun n => evolution (R n) t x) atTop (𝓝 (evolution C t x)))
    (hv : ∀ t x, Tendsto (fun n => evolution (T n) t x) atTop (𝓝 (evolution D t x))) :
    Ratio A B C D := by
  intro t x
  exact tendsto_nhds_unique_of_eventuallyEq ((hp t x).inner (𝕜 := ℂ) (hq t x))
    ((hu t x).inner (hv t x)) (Eventually.of_forall fun n => hr n t x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
