module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Flatten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A translated compactly supported magnetic test agrees
exactly with the corresponding raw field evaluation. The support
condition only concerns the fixed open physical half-cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical QFTInfra.Foundation Scaling
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block
open Letter.Bump (unit mesh)
open Letter
local notation "Ω" => SpinConfiguration 2

variable {f : RealTest} {o i x : Site} {l : ℕ}

def Interior (f : RealTest) : Prop := ∀ p, 1/2 < ‖p‖ → f p = 0

theorem Interior.support (hf : Interior f) (he : x ∉ box l) : f (point l x) = 0 := by
  apply hf
  rw [norm_point,lt_div_iff₀ (Nat.cast_pos.mpr (width_pos _)),width]
  push_cast
  have h : ((l+1 : ℕ):ℝ) ≤ ‖x‖ := by
    rw [← dist_zero_right,← Scaling.Equator.Window.Prediction.gap_cast]
    apply Nat.cast_le.mpr
    have hh : ¬ Scaling.Equator.Window.Prediction.gap 0 x ≤ l := by
      rwa [Scaling.Equator.Window.Prediction.gap_le,origin]
    omega
  push_cast at h
  linarith only [h]

theorem field_raw {S : LatticeFamily} (ν : State) (hS : IsRawField S) (hf : Interior f)
    (l : ℕ) (i : Site) (j : Fin 2) (σ : Ω) :
    field ν 0 l f j i σ =
      Bump.scale ν l * S (mesh l) σ (Bump.translate i (componentTest (N := 2) j f)) := by
  let g := Bump.translate i (componentTest (N := 2) j f)
  have h : HasSum (fun x : Site => unit ν l 1 * f (point l (x-center 0 l i)) * (σ x).val j)
      (Bump.scale ν l * S (mesh l) σ g) := by
    refine (((hS (mesh l)).2 σ g).mul_left (Bump.scale ν l)).congr_fun fun x => ?_
    simp only [g,Bump.translate,SchwartzMap.compSubConstCLM_apply,mul_one]
    symm
    change Bump.scale ν l * ((mesh l).val ^ 3 *
      inner ℝ (componentTest (N := 2) j f (location (mesh l) x - (fun j => (i j : ℝ))))
        (σ x).val) = _
    rw [Bump.point_zero,inner_componentTest (N := 2) j,← Bump.volume_scale]
    change Bump.scale ν l * ((mesh l).val ^ 3 *
      (f (point l (x-center 0 l i)) * (σ x).val j)) = _
    ring
  rw [field,magnetic_shift,Stress.Fixed.Construction.Signal.field]
  refine (h.unique (hasSum_sum_of_ne_finset_zero (s := move (center 0 l i) (box l))
    (fun x hx => ?_))).symm
  have he : x - center 0 l i ∉ box l := fun h₁ => hx (by
    simpa only [add_sub_cancel] using (mem_move (center 0 l i) _).mpr h₁)
  rw [hf.support he,mul_zero,zero_mul]

variable {I : Type}

def readings (ν : State) (o : Site) (l : ℕ) (f : I → RealTest)
    (j : I → Fin 2) (i : Site) (σ : Ω) : I → ℝ := fun d => field ν o l (f d) (j d) i σ

theorem continuous_readings (ν : State) (o : Site) (l : ℕ) (f : I → RealTest)
    (j : I → Fin 2) (i : Site) : Continuous (readings ν o l f j i) :=
  continuous_pi fun _ => continuous_field ..

theorem bound [Fintype I] (f : I → RealTest) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ d l, ∀ x ∈ box l, |f d (point l x)| ≤ W := by
  obtain ⟨W,hW⟩ := (isCompact_closedBall (0:Point 2) 1).exists_bound_of_continuousOn
    (continuous_pi (fun d => (f d).continuous)).continuousOn
  refine ⟨max 1 W,le_max_left _ _,?_⟩
  intro d l x hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (fun u => f u (point l x)) d).trans
    ((hW _ (point_mem hx)).trans (le_max_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
