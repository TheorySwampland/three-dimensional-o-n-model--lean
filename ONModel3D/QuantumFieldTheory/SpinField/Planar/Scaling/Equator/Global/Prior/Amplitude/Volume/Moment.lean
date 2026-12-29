module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Master
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Small
import Mathlib.Tactic.Linarith

/-! # Small end-to-end information

One more moment of the logarithm of the kernel makes the mean excess
over a high level small. Optimizing the level gives a power of the
information between the two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open UniqueCFT.Entropy
open Plane (layer data sample record)

variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {p K V : ℝ}

/-- The logarithm of the kernel is the combination of information densities
in the statement, almost surely in the free cube. -/
theorem excess_eq (c : Cut n Z A B T) :
    ∀ᵐ σ ∂(sample n).toMeasure, excess n Z A B T σ = above n Z A B T 0 σ := by
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  filter_upwards [point_eq hz ha hb (ends_disjoint c),
    point_eq hz (Finset.union_subset ha hb) c.inside (ends_record c)] with σ h₁ h₂
  rw [excess,above,log_kernel c,h₁,h₂,sub_zero]

theorem above_depends (c : Cut n Z A B T) (V : ℝ) :
    DependsOn (above n Z A B T V) (box n : Set Site) := by
  have hs : flat (layer n) ∪ T ⊆ box n :=
    Finset.union_subset (fun _ hx => (mem_layer.mp hx).1) c.inside
  intro σ τ h
  exact congrArg (fun r => max 0 (Real.log r - V)) (kernel_depends c fun x hx => h x (hs hx))

theorem expect_moment (c : Cut n Z A B T) (hp : 0 < p) :
    (∫ σ, excess n Z A B T σ ^ p ∂(sample n).toMeasure) =
      (cube n).expect fun σ => above n Z A B T 0 σ ^ p := by
  have h : (∫ σ, excess n Z A B T σ ^ p ∂(sample n).toMeasure) =
      ∫ σ, above n Z A B T 0 σ ^ p ∂(sample n).toMeasure :=
    integral_congr_ae ((excess_eq c).mono fun σ hσ => congrArg (· ^ p) hσ)
  rw [h]
  exact cube_integral (Finset.Subset.refl _)
    ((continuous_above 0).rpow_const fun _ => Or.inr hp.le)
    fun σ τ hs => congrArg (· ^ p) (above_depends c 0 hs)

theorem expect_level (c : Cut n Z A B T) (hp : 1 < p) (hV : 0 < V)
    (hK : (∫ σ, excess n Z A B T σ ^ p ∂(sample n).toMeasure) ≤ K ^ p) :
    (cube n).expect (above n Z A B T V) ≤ K ^ p * V ^ (1-p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rw [expect_moment c hp₀] at hK
  have hc : Continuous fun σ => above n Z A B T 0 σ ^ p :=
    (continuous_above 0).rpow_const fun _ => Or.inr hp₀.le
  have h := (cube n).expect_mono (F := above n Z A B T V)
    (G := fun σ => V ^ (1-p) * above n Z A B T 0 σ ^ p) (continuous_above V)
    (continuous_const.mul hc) fun σ => by
      have h := Amplitude.Schmidt.tail_moment hp (y := Real.log (kernel n Z A B T σ)) hV
      rw [mul_comm] at h
      rw [above,above,sub_zero]
      exact h
  rw [(cube n).expect_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hV.le _)).trans_eq ?_)
  exact mul_comm _ _

end Volume

open UniqueCFT.Entropy Volume in
/-- With a moment of the logarithm of the amplitude, small information
between the ends gives small averaged entropy. -/
theorem small_bound : Small := by
  intro p hp
  obtain ⟨C,hC,h⟩ := Amplitude.Schmidt.small hp
  refine ⟨C,hC,fun n Z A B T c K hK hm => ?_⟩
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  refine h _ _ K (le_min zero_le_one (cmi_nonneg hz ha hb (ends_disjoint c))) hK fun V hV => ?_
  have h₁ := record_bound c hV.le
  have h₂ := expect_level c hp hV hm
  linarith

namespace Volume

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
