module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double
import Mathlib.Tactic.FieldSimp

/-! # The two entrances determine the critical wired second harmonic

First absorb the terminal product into the averaged charged observable
and a small multiple of the ordinary return. Rejoining the two prefixes
brings both quantities back to the common exterior root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Arrival (average visit)

variable {ν : State} {α C K δ : ℝ} {s d N : ℕ}

private theorem domain (s N : ℕ) : inner s N ⊆ inner (8*s) N := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨j,mem_left.mpr
    (Critical.Cut.box_subset (by omega : s ≤ 8*s) (mem_left.mp hj)),rfl⟩

private theorem inside (hN : 3*s ≤ N) : ∀ x ∈ box (3*s), sample N x ∈ inner (8*s) N := by
  intro x hx
  refine mem_image.mpr ⟨Thermal.Length.Arrival.place N 0 x,mem_left.mpr ?_,rfl⟩
  rw [Thermal.Length.Arrival.place_eq (fun _ hu =>
    Critical.Cut.box_subset hN (by rwa [zero_add])) _ hx,zero_add]
  exact Critical.Cut.box_subset (by omega : 3*s ≤ 8*s) hx

theorem rejoin (h : Growth ν α C) (hK : 0 < K) (hp : Port.Bound ν K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s d : ℕ, 1 ≤ s → 4096*s ≤ d → ∀ᶠ N : ℕ in atTop,
      mass s d N ≤ B * (amplitude ν d / amplitude ν s) +
        ε * (visit (graph d N) 1 none none (· ∈ inner (8*s) N)).toReal := by
  let δ := ε / K^2
  have hδ : 0 < δ := div_pos he (pow_pos hK _)
  obtain ⟨A,hA,ha⟩ := averaged h
  obtain ⟨D,hD,ht⟩ := terminal h hK hp hδ
  refine ⟨priceOf K D δ * A,mul_nonneg (priceOf_nonneg hD hδ) hA.le,?_⟩
  intro s d hs hd
  filter_upwards [eventually_ge_atTop (3*s),ha s d hs hd,
    ht s d hs hd] with N hN h₁ h₂
  have hx : none ∉ inner (8*s) N := by simp [inner]
  have hb := axial_pos h.free s
  have h₃ := div_nonneg (priceOf_nonneg (K := K) hD hδ) hb.le
  have h₄ := mul_nonneg (sq_nonneg K) hδ.le
  have hh := Contact.double (graph d N) (inner s N) (inner (8*s) N) none (box (3*s))
    (sample N) (domain s N) hx (inside hN) h₃ h₄ h₂
  rw [show K^2 * δ = ε from mul_div_cancel₀ _ (pow_pos hK _).ne'] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h₁ h₃).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
