module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Master
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the conditional record entropy at every temperature
by the two classical information costs.
Small conditional entropy from a logarithmic moment at
the same temperature as the classical record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open Equator.Plane (layer data)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (width mean inside_flat ends_record ends_disjoint)

variable (β : ℝ)
variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {V : ℝ}

theorem defect_eq (n k : ℕ) :
    defect β n k = Real.exp (9 * (rate β n * (2 * Real.pi)) * (1/2:ℝ)^k) - 1 := by
  rw [defect,width]
  exact congrArg (fun r => Real.exp r - 1) (by ring)

/-- One inequality for all levels. The last term is the mean excess of
the logarithm of the kernel over the level. -/
theorem record_bound (c : Cut n Z A B T) (hV : 0 ≤ V) :
    record β n Z A ≤ 9 * V * min 1 (Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B)) +
      17 * Real.exp (-V) + 16 * (cube β n).expect (above β n Z A B T V) := by
  refine le_of_tendsto_of_tendsto' (tendsto_stage β n Z A)
    (Equator.Prior.Amplitude.Schmidt.level_limit (9 * (rate β n * (2 * Real.pi))) V
      (Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B)) A.card ((cube β n).expect (above β n Z A B T V)))
    fun k => ?_
  have h := stage_bound β c hV k
  rwa [defect_eq β] at h

theorem expect_above (c : Cut n Z A B T) : (cube β n).expect (above β n Z A B T 0) ≤
    Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B) / 2 +
      Equator.Prior.cmi (sample β n) (flat Z) (flat A ∪ flat B) T + 3/2 := by
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  let w := cube β n
  let f := w.info (flat Z ∪ flat A) (flat Z ∪ flat B)
  let g := w.info (flat Z ∪ (flat A ∪ flat B)) (flat Z ∪ T)
  have cf : Continuous f := w.continuous_info _ _
  have cg : Continuous g := w.continuous_info _ _
  have nf : Continuous fun σ => max 0 (-f σ) := continuous_const.max cf.neg
  have ng : Continuous fun σ => max 0 (-g σ) := continuous_const.max cg.neg
  have h := w.expect_mono (F := above β n Z A B T 0)
    (G := fun σ => (1/2 * f σ + g σ) + (1/2 * max 0 (-f σ) + max 0 (-g σ)))
    (continuous_above β 0) (((continuous_const.mul cf).add cg).add ((continuous_const.mul nf).add ng))
    fun σ => by
      have h₁ := le_max_left 0 (-f σ)
      have h₂ := le_max_right 0 (-f σ)
      have h₃ := le_max_left 0 (-g σ)
      have h₄ := le_max_right 0 (-g σ)
      rw [above,log_kernel β c]
      change max 0 (f σ / 2 + g σ - 0) ≤ _
      exact max_le (by linarith) (by linarith)
  have e₁ := w.expect_add (F := fun σ => 1/2 * f σ + g σ)
    (G := fun σ => 1/2 * max 0 (-f σ) + max 0 (-g σ))
    ((continuous_const.mul cf).add cg) ((continuous_const.mul nf).add ng)
  have e₂ := w.expect_add (F := fun σ => 1/2 * f σ) (G := g) (continuous_const.mul cf) cg
  have e₃ := w.expect_add (F := fun σ => 1/2 * max 0 (-f σ)) (G := fun σ => max 0 (-g σ))
    (continuous_const.mul nf) ng
  rw [e₁,e₂,e₃,w.expect_const_mul,w.expect_const_mul] at h
  have h₁ := w.expect_negative (flat Z ∪ flat A) (flat Z ∪ flat B)
  have h₂ := w.expect_negative (flat Z ∪ (flat A ∪ flat B)) (flat Z ∪ T)
  rw [cmi_eq β hz ha hb (ends_disjoint c),
    cmi_eq β hz (Finset.union_subset ha hb) c.inside (ends_record c)]
  change (cube β n).expect (above β n Z A B T 0) ≤ w.expect f / 2 + w.expect g + 3/2
  change w.expect (fun σ => max 0 (-f σ)) ≤ 1 at h₁
  change w.expect (fun σ => max 0 (-g σ)) ≤ 1 at h₂
  linarith

end Volume

open Equator.Prior.Volume (inside_flat ends_disjoint ends_record)
open Volume in
/-- The averaged entropy after reading any planar set of angles is
bounded by two classical informations. -/
theorem amplitude_bound : Amplitude := by
  refine ⟨41,by norm_num,fun β n Z A B T c => ?_⟩
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  have h := record_bound β c le_rfl
  have h₁ := expect_above β c
  have h₂ := cmi_nonneg β hz ha hb (ends_disjoint c)
  have h₃ := cmi_nonneg β hz (Finset.union_subset ha hb) c.inside (ends_record c)
  rw [mul_zero,zero_mul,zero_add,neg_zero,Real.exp_zero,mul_one] at h
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open Equator.Plane (layer data)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (mem_layer inside_flat ends_record ends_disjoint)

variable (β : ℝ)
variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {p K V : ℝ}

/-- The logarithm of the kernel is the combination of information densities
in the statement, almost surely in the free cube. -/
theorem excess_eq (c : Cut n Z A B T) :
    ∀ᵐ σ ∂(sample β n).toMeasure, excess β n Z A B T σ = above β n Z A B T 0 σ := by
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  filter_upwards [point_eq β hz ha hb (ends_disjoint c),
    point_eq β hz (Finset.union_subset ha hb) c.inside (ends_record c)] with σ h₁ h₂
  rw [excess,above,log_kernel β c,h₁,h₂,sub_zero]

theorem above_depends (c : Cut n Z A B T) (V : ℝ) :
    DependsOn (above β n Z A B T V) (box n : Set Site) := by
  have hs : flat (layer n) ∪ T ⊆ box n :=
    Finset.union_subset (fun _ hx => (mem_layer.mp hx).1) c.inside
  intro σ τ h
  exact congrArg (fun r => max 0 (Real.log r - V)) (kernel_depends β c fun x hx => h x (hs hx))

theorem expect_moment (c : Cut n Z A B T) (hp : 0 < p) :
    (∫ σ, excess β n Z A B T σ ^ p ∂(sample β n).toMeasure) =
      (cube β n).expect fun σ => above β n Z A B T 0 σ ^ p := by
  have h : (∫ σ, excess β n Z A B T σ ^ p ∂(sample β n).toMeasure) =
      ∫ σ, above β n Z A B T 0 σ ^ p ∂(sample β n).toMeasure :=
    integral_congr_ae ((excess_eq β c).mono fun σ hσ => congrArg (· ^ p) hσ)
  rw [h]
  exact cube_integral β (Finset.Subset.refl _)
    ((continuous_above β 0).rpow_const fun _ => Or.inr hp.le)
    fun σ τ hs => congrArg (· ^ p) (above_depends β c 0 hs)

theorem expect_level (c : Cut n Z A B T) (hp : 1 < p) (hV : 0 < V)
    (hK : (∫ σ, excess β n Z A B T σ ^ p ∂(sample β n).toMeasure) ≤ K ^ p) :
    (cube β n).expect (above β n Z A B T V) ≤ K ^ p * V ^ (1-p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rw [expect_moment β c hp₀] at hK
  have hc : Continuous fun σ => above β n Z A B T 0 σ ^ p :=
    (continuous_above β 0).rpow_const fun _ => Or.inr hp₀.le
  have h := (cube β n).expect_mono (F := above β n Z A B T V)
    (G := fun σ => V ^ (1-p) * above β n Z A B T 0 σ ^ p) (continuous_above β V)
    (continuous_const.mul hc) fun σ => by
      have h := Equator.Prior.Amplitude.Schmidt.tail_moment hp (y := Real.log (kernel β n Z A B T σ)) hV
      rw [mul_comm] at h
      rw [above,above,sub_zero]
      exact h
  rw [(cube β n).expect_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hV.le _)).trans_eq ?_)
  exact mul_comm _ _

end Volume

open Equator.Prior.Volume (inside_flat ends_disjoint ends_record)
open Volume in
/-- With a moment of the logarithm of the amplitude, small information
between the ends gives small averaged entropy. -/
theorem small_bound : Small := by
  intro p hp
  obtain ⟨C,hC,h⟩ := Equator.Prior.Amplitude.Schmidt.small hp
  refine ⟨C,hC,fun β n Z A B T c K hK hm => ?_⟩
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  refine h _ _ K (le_min zero_le_one (cmi_nonneg β hz ha hb (ends_disjoint c))) hK fun V hV => ?_
  have h₁ := record_bound β c hV.le
  have h₂ := expect_level β c hp hV hm
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
