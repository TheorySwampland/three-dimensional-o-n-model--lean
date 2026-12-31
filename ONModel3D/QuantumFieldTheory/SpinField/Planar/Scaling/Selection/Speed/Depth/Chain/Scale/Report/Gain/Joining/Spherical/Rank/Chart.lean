module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Label

/-! Surjectivity with quantitative witnesses gives the coordinate equivalence after identifying the dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Rank

open Filter Network.Flow
open Network.Flow.Cut (Combination probe synth synth_apply weighted)
open scoped Topology Classical


variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


def read (U : Submodule ℝ (Hall K Δ)) (x : Fin m → Combination) :
    U →ₗ[ℝ] Fin m → ℝ :=
  (probe (labels K Δ ∘ x)).toLinearMap.comp U.subtype

structure Reach (U : Submodule ℝ (Hall K Δ)) (x : Fin m → Combination) (M : ℝ) : Prop where
  bound : ∀ y, ‖read U x y‖ ≤ M * ‖y‖
  onto : ∀ z, ∃ y, read U x y = z ∧ ‖y‖ ≤ M * ‖z‖

variable {U : Submodule ℝ (Hall K Δ)} {x : Fin m → Combination}

theorem Reach.surjective (h : Reach U x M) : Function.Surjective (read U x) := by
  intro z
  obtain ⟨y,hy,_⟩ := h.onto z
  exact ⟨y,hy⟩

theorem Reach.rank [FiniteDimensional ℝ U] (h : Reach U x M) : m ≤ size U := by
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective h.surjective

structure Chart (U : Submodule ℝ (Hall K Δ)) (x : Fin m → Combination) (M : ℝ) where
  coord : U ≃ₗ[ℝ] Fin m → ℝ
  law : ∀ y, coord y = read U x y
  forward : ∀ y, ‖coord y‖ ≤ M * ‖y‖
  backward : ∀ z, ‖coord.symm z‖ ≤ M * ‖z‖

theorem Reach.chart [FiniteDimensional ℝ U] (h : Reach U x M) (hr : size U = m) :
    Nonempty (Chart U x M) := by
  have he : Module.finrank ℝ U = Module.finrank ℝ (Fin m → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact hr
  let e := LinearEquiv.ofBijective (read U x)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr h.surjective,h.surjective⟩
  refine ⟨⟨e,fun _ => rfl,h.bound,fun z => ?_⟩⟩
  obtain ⟨y,hy,hn⟩ := h.onto z
  rw [show e.symm z = y from (e.symm_apply_eq.mpr hy.symm)]
  exact hn

private theorem solve (T : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) (ha : ‖1-T‖ ≤ 1/2)
    (z : Fin m → ℝ) : ∃ y, T y = z ∧ ‖y‖ ≤ 2 * ‖z‖ := by
  have ht (y : Fin m → ℝ) : ‖y‖ ≤ 2*‖T y‖ := by
    have he : ‖y - T y‖ ≤ 1/2 * ‖y‖ := (1-T).le_of_opNorm_le ha y
    linarith only [he,norm_sub_norm_le y (T y)]
  have hi : Function.Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    have h := ht y
    rw [show T y = 0 from hy,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi z
  exact ⟨y,hy,(ht y).trans_eq (congrArg (fun w => 2 * ‖w‖) (show T y = z from hy))⟩

theorem reach [FiniteDimensional ℝ U] {L C : ℝ}
    (hu : ‖probe (labels K Δ ∘ x)‖ ≤ L)
    (hv : ‖synth (labels K Δ ∘ x)‖ ≤ C)
    (hl : L ≤ M) (hc : 2*C ≤ M)
    (ha : ‖1 - ((probe (labels K Δ ∘ x)).comp U.starProjection).comp
      (synth (labels K Δ ∘ x))‖ ≤ 1/2) :
    Reach U x M := by
  let T := ((probe (labels K Δ ∘ x)).comp U.starProjection).comp (synth (labels K Δ ∘ x))
  refine ⟨fun y => (Cut.probe (labels K Δ ∘ x)).le_of_opNorm_le (hu.trans hl) y.val,
    fun z => ?_⟩
  obtain ⟨y,hy,ht⟩ := solve T ha z
  refine ⟨U.orthogonalProjectionOnto (synth (labels K Δ ∘ x) y),hy,?_⟩
  have hC := (norm_nonneg _).trans hv
  refine (U.norm_orthogonalProjectionOnto_apply_le _).trans
    (((synth (labels K Δ ∘ x)).le_of_opNorm_le hv y).trans ((mul_le_mul_of_nonneg_left ht hC).trans ?_))
  rw [← mul_assoc,mul_comm C 2]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end Rank

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
