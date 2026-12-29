module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
import Mathlib.Tactic.FieldSimp

/-! Charge the return to the true annular graph and preserve the same
remainder fraction at every temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Bridge (response)
open Thermal.Ring.Patch (fixed)
open Thermal.Length.Weak (mem_left fixed_nonneg)
open Thermal.Length.Arrival (average visit)
open NonGaussian.Bridge.Chain.Signed (environment)
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Wired.Pair (absorb priceOf priceOf_nonneg)
open Equator.Window.Ramp.Budget.Trial.Wired.Contact (double)
variable {K δ A ε : ℝ} {s N : ℕ}

theorem terminal (ht : Current.BoundedTwist) (hK : 0 < K) (hp : Port K)
    (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → 4096*s ≤ d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
    ∀ (u v : Option ↥(box N)),
      u ∈ Trial.Wired.Pair.inner (8*s) N → (∃ z, z ∉ Trial.Wired.Pair.inner (8*s) N ∧ (graph β d N).jump z u ≠ 0) →
      v ∈ Trial.Wired.Pair.inner (8*s) N → (∃ z, z ∉ Trial.Wired.Pair.inner (8*s) N ∧ (graph β d N).jump z v ≠ 0) →
    ∀ q : Option ↥(box N) → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ i ∈ Trial.Wired.Pair.inner (8*s) N, q i = 1) →
      fixed (environment (graph β d N) q) u (Trial.Wired.Pair.inner s N) *
        fixed (environment (graph β d N) q) v (Trial.Wired.Pair.inner s N) ≤
      priceOf K D δ / axial (XY.freeState β) s *
        average (graph β d N) (box (3*s)) (Length.Weak.sample N) u v q +
        (K^2 * δ) * response (graph β d N) q u v := by
  obtain ⟨α,C,_,_,hc,hrow⟩ := Power.rows_of_current ht
  obtain ⟨D,hD,hw⟩ := Wired.window (α := α) hc ht
  refine ⟨D,hD,fun β s d hs hd hm => ?_⟩
  filter_upwards [hp β s d hs hd hm,hw β s d hs hd (hrow β β.property d hm)] with N he hf
  intro u v hu hu' hv hv' q hq hq' hi
  rw [← leg_sq β]
  refine absorb _ _ _ _ _ _ (leg_pos β s) hK hD hδ ?_ (fixed_nonneg ..)
    (fixed_nonneg ..) (he q hq hq' hi u hu hu') (he q hq hq' hi v hv hv')
  rw [leg_sq β]
  exact hf q hq'

private theorem domain (s N : ℕ) : Trial.Wired.Pair.inner s N ⊆ Trial.Wired.Pair.inner (8*s) N := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨j,mem_left.mpr
    (Critical.Cut.box_subset (by omega : s ≤ 8*s) (mem_left.mp hj)),rfl⟩

private theorem inside (hN : 3*s ≤ N) : ∀ x ∈ box (3*s), Length.Weak.sample N x ∈ Trial.Wired.Pair.inner (8*s) N := by
  intro x hx
  refine mem_image.mpr ⟨Thermal.Length.Arrival.place N 0 x,mem_left.mpr ?_,rfl⟩
  rw [Thermal.Length.Arrival.place_eq (fun _ hu =>
    Critical.Cut.box_subset hN (by rwa [zero_add])) _ hx,zero_add]
  exact Critical.Cut.box_subset (by omega : 3*s ≤ 8*s) hx

theorem rejoin (ht : Current.BoundedTwist) (ha : 0 < A) (hav : Average A) (hK : 0 < K) (hp : Port K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → 4096*s ≤ d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
      mass β s d N ≤ B * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s) +
        ε * (visit (graph β d N) 1 none none (· ∈ Trial.Wired.Pair.inner (8*s) N)).toReal := by
  let δ := ε / K^2
  have hδ : 0 < δ := div_pos he (pow_pos hK _)
  obtain ⟨D,hD,hterminal⟩ := terminal ht hK hp hδ
  refine ⟨priceOf K D δ * A,mul_nonneg (priceOf_nonneg hD hδ) ha.le,?_⟩
  intro β s d hs hd hm
  filter_upwards [eventually_ge_atTop (3*s),hav β s d hs hd hm,
    hterminal β s d hs hd hm] with N hN h₁ h₂
  have hx : none ∉ Trial.Wired.Pair.inner (8*s) N := by simp [Trial.Wired.Pair.inner]
  have hb := (Length.Return.Active.band β).axial_pos s
  have h₃ := div_nonneg (priceOf_nonneg (K := K) hD hδ) hb.le
  have h₄ := mul_nonneg (sq_nonneg K) hδ.le
  have hh := double (graph β d N) (Trial.Wired.Pair.inner s N) (Trial.Wired.Pair.inner (8*s) N) none (box (3*s))
    (Length.Weak.sample N) (domain s N) hx (inside hN) h₃ h₄ h₂
  rw [show K^2 * δ = ε from mul_div_cancel₀ _ (pow_pos hK _).ne'] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h₁ h₃).trans_eq ?_
  field_simp

/-- The enlargement `a` is fixed before the small coefficient `ε`.
The cutoff ratio `L` and the ordinary term `K` may depend on it. -/
def Step (a L : ℕ) (K ε : ℝ) : Prop :=
  ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → L * s < d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
    mass β s d N ≤ K * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s) + ε * mass β (a*s) d N

theorem step (ht : Current.BoundedTwist) (ha : 0 < A) (hav : Average A) (hK : 0 < K) (hp : Port K)
    (he : 0 < ε) : ∃ B : ℝ, Step 8 4096 B ε := by
  obtain ⟨B,_,hb⟩ := rejoin ht ha hav hK hp he
  refine ⟨B,fun β s d hs hd hm => ?_⟩
  filter_upwards [hb β s d hs hd.le hm] with N hN
  have hx : none ∉ Trial.Wired.Pair.inner (8*s) N := by simp [Trial.Wired.Pair.inner]
  exact hN.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Trial.Wired.Hit.bound (graph β d N) (Trial.Wired.Pair.inner (8*s) N) none hx) he.le))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
