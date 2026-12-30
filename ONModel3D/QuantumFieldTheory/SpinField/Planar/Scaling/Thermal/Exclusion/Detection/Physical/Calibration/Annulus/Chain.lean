module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Root
import Mathlib.Tactic.Ring

/-! Removing part of a hole adds precisely its conditional information
to the relative entropy of the independent reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus

open Critical (Spacing)
open Filter Finset MeasureTheory
open Equator.Loop.Time.Light (Index Patch)
open Equator.Loop.Time.Light.Wave (rest restrictBits)
open Equator.Plane (Bit sample data)
open Equator.Prior.Square (shannon)
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Law (Words bits mass reference root)
open Planar.Recovery.Plane.Arm.Intersection (weight_rest_pos reference_pos mass_pos)
open UniqueCFT.Entropy (cmi cmi_chain)
open scoped Classical Real

variable (a : ℕ → Spacing) {X Y B : Set ℂ} (p : Index)

private theorem log_ratio (h : B ⊆ Y) (hd : Disjoint X Y) :
    (∑ w : Words p, reference a X B p w *
      Real.log (reference a X B p w / reference a X Y p w)) =
    ∑ w : Words p, mass p w *
      Real.log (reference a X B p w / reference a X Y p w) := by
  let μ := data (sample p.2.1)
  let D := Patch.total p
  let L := bits a B p
  let A := bits a X p
  let R := bits a Y p
  have hl : L ⊆ R := fun k hk => (Law.mem_bits a Y p k).mpr
    ((Law.mem_bits a B p k).mp hk |>.imp_right fun hv => h hv)
  have h₁ : D \ (A ∪ L) ⊆ D \ L := sdiff_subset_sdiff_right D subset_union_right
  have h₂ : D \ R ⊆ D \ L := sdiff_subset_sdiff_right D hl
  have h₃ : D \ (A ∪ R) ⊆ D \ L := sdiff_subset_sdiff_right D (hl.trans subset_union_right)
  let b := fun {s : Finset Bit} (x : UniqueCFT.Entropy.Pattern s) =>
    Real.log (UniqueCFT.Entropy.weight μ x)
  let f := fun w : UniqueCFT.Entropy.Pattern (D \ L) =>
    b w - b (restrictBits h₁ w) - b (restrictBits h₂ w) + b (restrictBits h₃ w)
  have hf (w : Words p) : Real.log (reference a X B p w / reference a X Y p w) =
      f (rest L w) := by
    rw [Real.log_div (reference_pos a X B p w).ne' (reference_pos a X Y p w).ne']
    change Real.log (Law.splitWeight μ A L w) - Real.log (Law.splitWeight μ A R w) =
      b (rest L w) - b (rest (A ∪ L) w) - b (rest R w) + b (rest (A ∪ R) w)
    have hs (Z : Finset Bit) : Real.log (Law.splitWeight μ A Z w) =
        b (rest A w) + b (rest Z w) - b (rest (A ∪ Z) w) := by
      rw [Law.splitWeight,
        Real.log_div (mul_pos (weight_rest_pos p A w) (weight_rest_pos p Z w)).ne'
          (weight_rest_pos p _ w).ne',
        Real.log_mul (weight_rest_pos p A w).ne' (weight_rest_pos p Z w).ne']
    rw [hs,hs]
    ring
  simp_rw [hf]
  simp_rw [Law.reference_symm a X B p]
  exact Law.reference_marginal a B X p (hd.mono_right h).symm f

theorem split_chain (h : B ⊆ Y) (hd : Disjoint X Y) :
    (∑ w : Words p, reference a X B p w *
      Real.log (reference a X B p w / reference a X Y p w)) =
    cmi (shannon (data (sample p.2.1))) (bits a X p)
      (Patch.total p \ (bits a X p ∪ bits a Y p)) (bits a Y p \ bits a B p) := by
  let D := Patch.total p
  let A := bits a X p
  let L := bits a B p
  let R := bits a Y p
  have hl : L ⊆ R := fun k hk => (Law.mem_bits a Y p k).mpr
    ((Law.mem_bits a B p k).mp hk |>.imp_right fun hv => h hv)
  have hstep : D \ (A ∪ R) ∪ R \ L = D \ (A ∪ L) := by
    ext k
    have h₁ : k ∈ L → k ∈ R := @hl k
    have h₂ : k ∈ R → k ∈ D := @Law.bits_le a Y p k
    have h₃ : k ∈ A → k ∈ R → False := fun hk => disjoint_left.mp (Law.bits_disjoint a X Y p hd) hk
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro (⟨hk,hk'⟩ | ⟨hk,hk'⟩)
      · exact ⟨hk,fun ha => hk' (ha.imp_right h₁)⟩
      · exact ⟨h₂ hk,fun ha => ha.elim (fun hx => h₃ hx hk) hk'⟩
    · rintro ⟨hk,hk'⟩
      by_cases hr : k ∈ R
      · exact Or.inr ⟨hr,fun hv => hk' (.inr hv)⟩
      · exact Or.inl ⟨hk,fun ha => ha.elim (fun hx => hk' (.inl hx)) hr⟩
  have he (T : Set ℂ) (ht : Disjoint X T) :
      (∑ w : Words p, mass p w * Real.log (mass p w / reference a X T p w)) =
        cmi (shannon (data (sample p.2.1))) A (D \ (A ∪ bits a T p)) (bits a T p) :=
    Planar.Recovery.Plane.Arm.Collar.sum_log_splitWeight _ (Law.bits_le a X p)
      (Law.bits_le a T p) (Law.bits_disjoint a X T p ht)
  have hc := cmi_chain (shannon (data (sample p.2.1))) A (D \ (A ∪ R)) (R \ L) L
  rw [sdiff_union_of_subset hl,hstep] at hc
  rw [log_ratio a p h hd]
  refine Eq.trans ?_ (((congrArg₂ (· - ·) (he Y hd) (he B (hd.mono_right h)))).trans
    (sub_eq_of_eq_add hc))
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sub, Real.log_div (mass_pos p w).ne' (reference_pos a X Y p w).ne',
    Real.log_div (mass_pos p w).ne' (reference_pos a X B p w).ne',
    Real.log_div (reference_pos a X B p w).ne' (reference_pos a X Y p w).ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus
end
