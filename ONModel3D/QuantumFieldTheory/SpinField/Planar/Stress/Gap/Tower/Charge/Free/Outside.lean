module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Scale

/-! # Separation of the exterior legs in a magnetic collision -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

open Gap.Free.Motion (exceptions)
local notation "p₀" => basis 2

variable {m : ℕ} {a : Fin m → Space} {i : Fin m} {u : Space} {s : ℝ}

theorem outside (ha : Function.Injective a) (hi : a i = 0) :
    ∃ s : ℝ, 0 < s ∧ ∀ j, j ≠ i → 1 < ‖s • a j‖ := by
  have hu : ∀ᶠ s : ℝ in atTop, ∀ j, j ≠ i → 1 < ‖s • a j‖ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hp := norm_pos_iff.mpr (show a j ≠ 0 from fun he => hj (ha (he.trans hi.symm)))
    filter_upwards [eventually_gt_atTop (1/‖a j‖),eventually_gt_atTop (0:ℝ)] with s hs hs' _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs']
    exact (div_lt_iff₀ hp).mp hs
  exact ((eventually_gt_atTop (0:ℝ)).and hu).exists

theorem approach (a : Fin m → Space) (u : Space) :
    Tendsto (fun t : ℝ => translated a (t • u)) (𝓝[>] 0) (𝓝 a) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_pi_nhds.mpr fun j => ?_
  simpa only [zero_smul,add_zero] using! (h.smul_const u).const_add (a j)

theorem rescale_limit (hs : 0 < s) :
    Tendsto (fun t : ℝ => s*t) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.const_mul s,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos hs ht

theorem along_ray (ha : Function.Injective a) (hu : ‖u‖ = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Gap.Free.Motion.Admissible p₀ (translated a (t • u)) := by
  classical
  have h : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).smul_const u
  have e : 0 ∉ (exceptions p₀ a).erase 0 := Finset.notMem_erase _ _
  have h₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  filter_upwards [h ((exceptions p₀ a).erase 0 |>.finite_toSet.isClosed.isOpen_compl.mem_nhds e),
    self_mem_nhdsWithin] with t ht ht'
  refine regular ha fun hm => ht ?_
  exact Finset.mem_erase.mpr ⟨smul_ne_zero (show (0:ℝ) < t from ht').ne' h₀,hm⟩

theorem dilated (s t : ℝ) (a : Fin m → Space) (u : Space) :
    s • translated a (t • u) = translated (s • a) ((s*t) • u) := by
  funext j
  simp only [translated,Pi.smul_apply,smul_add,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
