module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Applying the straight-edge estimate after reflection. The transformed
condition itself may be unbounded, so reflection is used on arbitrary
open windows that avoid the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology

open Thin (slit Changes Straight)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {S T : Set Circle} {D A B P Q Z : Set ℂ}
    {x y a b c ε R L h : ℝ}

theorem pull (f : ℂ → ℂ) (u : Changes D A B P Q Z)
    (hp : IsOpen (f ⁻¹' P)) (hq : IsOpen (f ⁻¹' Q)) (hz : IsOpen (f ⁻¹' Z)) :
    Changes (f ⁻¹' D) (f ⁻¹' A) (f ⁻¹' B) (f ⁻¹' P) (f ⁻¹' Q) (f ⁻¹' Z) :=
  ⟨hp,hq,hz,preimage_mono u.mono,u.apart.preimage f,
    preimage_mono u.fixed,preimage_mono u.extra,preimage_mono u.change,preimage_mono u.probe⟩

private theorem flatten_change (u : Changes (ball 0 1) A B P Q Z)
    (ha : -I ∉ A) (hb : -I ∉ B) :
    -I ∉ Q ∧ -I ∉ Z ∧
    Changes (above 0) (flatten ⁻¹' A) (flatten ⁻¹' B)
      (flatten ⁻¹' P) (flatten ⁻¹' Q) (flatten ⁻¹' Z) := by
  have hq : -I ∉ Q := by
    intro hq
    exact (u.extra ⟨hq,by simp⟩).elim ha hb
  have hz : -I ∉ Z := fun hz => hb (u.probe hz)
  refine ⟨hq,hz,?_⟩
  rw [← flatten_disk]
  exact pull flatten u (open_flatten u.first (fun h => hq (u.mono h))) (open_flatten u.second hq)
    (open_flatten u.test hz)

theorem on_unit (hG : Circles G) (hΩ : ‖G.vacuum‖ = 1) (p : Straight G)
    (hS : IsCompact S) (hT : IsCompact T) (hs : Placed S x a) (ht : Placed T y b)
    (ha : 0 < a) (hb : 0 < b) (hxy : a+b < |x-y|) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ P Q Z,
      Changes (ball 0 1) (fringe 1 (c*h) S) (fringe 1 (c*h) T) P Q Z →
      chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z) ≤
        ENNReal.ofReal (ε*h) := by
  obtain ⟨m,hm⟩ := hG (-I) (Real.sqrt 2) (Real.sqrt_pos.mpr two_pos)
  have hv : (mirror m).act G.vacuum = G.vacuum := modularConjugation_vacuum m.1 m.2
  have hi {A : Set ℂ} (ho : IsOpen A) (hn : -I ∉ A) :
      (mirror m).image (planeNet G.net A) = planeNet G.net (flatten ⁻¹' A) :=
    (hm _ ho hn).trans (congrArg _ (image_flatten A))
  obtain ⟨C,hC,h₁⟩ := hs.tube hS hc
  obtain ⟨D,_,h₂⟩ := ht.tube hT hc
  filter_upwards [h₁,h₂,p ha hb hxy (hC.trans_le (le_max_left C D)) hε,
    self_mem_nhdsWithin] with h h₃ h₄ h₅ hh
  intro P Q Z u
  obtain ⟨hq,hz,hu⟩ := flatten_change u (fun hv => (h₃ _ hv).1 rfl) (fun hv => (h₄ _ hv).1 rfl)
  rw [← (mirror m).charge_eq hΩ,hv,hi u.first (fun h => hq (u.mono h)),hi u.second hq,hi u.test hz]
  refine h₅ _ _ _ (hu.enlarge ?_ ?_)
  · rw [← image_flatten]
    rintro _ ⟨z,hz,rfl⟩
    have h₆ := (h₃ z hz).2
    exact ⟨h₆.1,h₆.2.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hh))⟩
  · rw [← image_flatten]
    rintro _ ⟨z,hz,rfl⟩
    have h₆ := (h₄ z hz).2
    exact ⟨h₆.1,h₆.2.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hh))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart
