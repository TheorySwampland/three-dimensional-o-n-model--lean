module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Estimate

/-! A one-leg tower replacement in the presence of the other forecasts.
The error is first projected onto the exterior record. Its fourth moment
there is enough, even when the original mark is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Finset PowerSeries
open scoped Classical

variable {Ω I Y : Type} {s : Finset Ω} {u : Finset I} {k : ℕ}
    {q A : Ω → ℝ} {f : Ω → I → Direction} {B W δ : ℝ}
    {D E : Ω → Direction} {π : Ω → Y}

/-- The zero version is used on empty and null fibers. -/
def mean (s : Finset Ω) (q : Ω → ℝ) (D : Ω → Direction) : Direction :=
  C (∑ x ∈ s, q x)⁻¹ * ∑ x ∈ s, C (q x) * D x

theorem mean_identity (hq : ∀ x ∈ s, 0 ≤ q x) (D : Ω → Direction) :
    ∑ x ∈ s, C (q x) * D x = ∑ x ∈ s, C (q x) * mean s q D := by
  rw [← sum_mul, ← map_sum, mean, ← mul_assoc, ← map_mul]
  by_cases h : ∑ x ∈ s, q x = 0
  · have hz := (sum_eq_zero_iff_of_nonneg hq).mp h
    rw [h, zero_mul, map_zero, zero_mul]
    exact sum_eq_zero fun x hx => by rw [hz x hx, map_zero, zero_mul]
  rw [mul_inv_cancel₀ h, map_one, one_mul]

def project (s : Finset Ω) (q : Ω → ℝ) (π : Ω → Y) (D : Ω → Direction) (x : Ω) : Direction :=
  mean (s.filter fun y => π y = π x) q D

/-- All other legs are read outside the replaced ring, and the true
weighted conditional sums of D and E agree on every exterior fiber. -/
structure Exterior (s : Finset Ω) (q : Ω → ℝ) (π : Ω → Y)
    (u : Finset I) (f : Ω → I → Direction) (D E : Ω → Direction) : Prop where
  outside : ∀ x ∈ s, ∀ y ∈ s, π x = π y → ∀ i ∈ u, f x i = f y i
  fiber : ∀ y ∈ s.image π,
    (∑ x ∈ s with π x = y, C (q x) * D x) = ∑ x ∈ s with π x = y, C (q x) * E x

theorem exterior_project (hq : ∀ x ∈ s, 0 ≤ q x)
    (ho : ∀ x ∈ s, ∀ y ∈ s, π x = π y → ∀ i ∈ u, f x i = f y i) :
    Exterior s q π u f D (project s q π D) := by
  refine ⟨ho, fun y _ => ?_⟩
  refine (mean_identity (s := s.filter fun x => π x = y)
    (fun x hx => hq x (mem_filter.mp hx).1) D).trans ?_
  exact sum_congr rfl fun x hx => by rw [project, (mem_filter.mp hx).2]

theorem Exterior.value_eq (h : Exterior s q π u f D E) (k : ℕ) :
    value s q k D u f = value s q k E u f := by
  have hm (x) (hx : x ∈ s) := mem_image_of_mem π hx
  unfold value
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm
    (fun x => q x * coeff k (E x * ∏ i ∈ u, f x i))]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  let L := ∏ i ∈ u, f z i
  have he (V : Ω → Direction) :
      (∑ x ∈ s with π x = π z, q x * coeff k (V x * ∏ i ∈ u, f x i)) =
      coeff k ((∑ x ∈ s with π x = π z, C (q x) * V x) * L) := by
    rw [sum_mul, map_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hπ⟩ := mem_filter.mp hx
    have hprod : (∏ i ∈ u, f x i) = L := prod_congr rfl (h.outside x hx z hz hπ)
    rw [hprod, mul_assoc, coeff_C_mul]
  rw [he D, he E, h.fiber (π z) (hm z hz)]

/-- A conditional replacement only needs its projected error. -/
def Small (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (u : Finset I)
    (f : Ω → I → Direction) (D : Ω → Direction) (δ : ℝ) : Prop :=
  ∃ (Y : Type) (π : Ω → Y) (E : Ω → Direction), Exterior s q π u f D E ∧
    ∑ x ∈ s, q x * testNorm k 1 (E x)^4 ≤ δ^4

theorem direct (h : ∑ x ∈ s, q x * testNorm k 1 (D x)^4 ≤ δ^4) :
    Small s q k u f D δ :=
  ⟨Ω, id, D, ⟨fun x _ y _ h i _ => congrArg (fun z => f z i) (show x = y from h), fun _ _ => rfl⟩, h⟩

theorem Small.bound (h : Small s q k u f D δ) (hc : Control s q k u f A B W) (hd : 0 ≤ δ) :
    |value s q k D u f| ≤ δ * W * (2*B)^u.card := by
  obtain ⟨_, _, E, he, hsmall⟩ := h
  rw [he.value_eq]
  exact hc.bound E hd hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
