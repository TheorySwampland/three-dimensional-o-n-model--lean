module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Ingress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Stop

/-! Discharge both ordinary clock budgets at every admissible
stop of the field path. This needs a comparison only with short
ordinary legs inside the original, intact region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length.Weak (level ghost erase response_erase)
open Scaling.Thermal.Length.Weak.Lower (bad portion cutoff)
open NonGaussian (betaChi)
open NonGaussian.Bridge (response response_mono)
open Critical.Drop (axial)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)
    (P : Site → I) {β f : ℝ} {s t B : ℕ} {q r : Option I → ℝ}

def threshold (β c : ℝ) (s t : ℕ) := cutoff c β s t * ((box (3*s)).card:ℝ)^2

def observed (q : Option I → ℝ) (s : ℕ) :=
  Weak.Loss.damage (ghost G S hh) q (box (3*s)) (some ∘ P)

def interior (q : I → ℝ) (β : ℝ) (B s : ℕ) : Prop :=
  ∀ i ∈ box (3*s), ∀ v ∈ box (s/B), spinTwoPoint (XY.freeState β) v ≤
    response G q (P i) (P (i+v)) + 12 * axial (XY.freeState β) s

omit [Fintype I] in
theorem reset_nonneg (hq : 0 ≤ q) (hr : 0 ≤ r) (he : r ≤ erase*q) :
    0 ≤ Function.update r none (q none) ∧ Function.update r none (q none) ≤ q ∧
      (Function.update r none (q none)) none = q none := by
  refine ⟨?_,?_,Function.update_self ..⟩
  · rintro (_|i)
    · simpa using hq none
    · simpa using hr (some i)
  rintro (_|i)
  · simp
  simpa [erase] using he (some i)

theorem full_erased (hr : 0 ≤ r) (he : r ≤ erase*q) (hu : full G (q ∘ some) P β s) :
    full (ghost G S hh) r (some ∘ P) β s := by
  intro i hi j hj
  have h₀ : r none = 0 := le_antisymm (by simpa [erase] using he none) (hr none)
  change response _ r (some (P i)) (some (P j)) ≤ _
  rw [erase_response G S hh h₀]
  exact (response_mono G (show r ∘ some ≤ q ∘ some from
    fun i => by simpa [erase] using he (some i)) _ _).trans (hu i hi j hj)

theorem clock_of_interior (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t)
    (hs : 6*t ≤ s) (hB : 6 ≤ B) (hc : 54 * slidingConstant * Weak.Lower.expense ≤ B)
    (hb : B ≤ s) (hi : interior G P (q ∘ some) β B s)
    (hq : 0 ≤ q) (hv : 0 < q none) (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (hcap : ∀ i ∈ box (3*s), response (ghost G S hh) q (some (P i)) none ≤ f)
    (hr : 0 ≤ r) (he : r ≤ erase*q)
    (hd : observed G S hh P q s (Function.update r none (q none)) ≤ threshold β (portion B) s t)
    {Z : Finset Site} (hz : Z ⊆ box (2*s)) :
    Clock (ghost G S hh) r (some ∘ P) (fun _ => erase*q) Z β (portion B) s t := by
  let u := Function.update r none (q none)
  obtain ⟨hu,hU,hv'⟩ := reset_nonneg hq hr he
  have h₀ : r none = 0 := le_antisymm (by simpa [erase] using he none) (hr none)
  have h₁ : u ∘ some = r ∘ some := by funext i; simp [u]
  have h₂ : f^2 / q none ≤ level β s ^ 2 := by
    rw [div_le_iff₀ hv]
    exact (pow_le_pow_left₀ hf hf' 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hv.le])
  have h₃ := Weak.Lower.portion_pos (show 1 ≤ B by omega)
  have h₄ : 1 ≤ s := by omega
  have hD (z) : (t:ℝ)^3 ≤ (tile t z).card := by rw [tile_card]; exact (tile_size ht).1
  have h₅ (z) : 0 < ((tile t z).card:ℝ) := (pow_pos (Nat.cast_pos.mpr ht) _).trans_le (hD z)
  constructor
  · intro z h
    have hT := tile_subset hs (hz h)
    have h' := Weak.Loss.physical_remove G S hh (box (3*s)) P hq hv hu hU hv'
      hT (h₅ z) (fun i hm => hcap i (hT hm))
      (hd.trans (Weak.Lower.for_square h₃ h₄ (hD z) β))
    have hu' : erase * u = r := by
      funext j
      cases j <;> simp [u,erase,h₀]
    rw [← Weak.Loss.erase_damage G S hh _ _ q u,hu'] at h'
    exact h'.trans (by linarith only [h₂])
  intro z h
  have hT := tile_subset hs (hz h)
  have h' := Weak.Lower.for_count h₃ hβ h₄ (show t ≤ s by omega) (hD z)
    ((Weak.Lower.physical G P S hh hβ hB hc hb (fun i hm => tile_room hB hs (hz h) hm)
      hq hv hu hU hv' hf hf' hcap (fun i hm => hi i (hT hm))).trans hd)
  change 2 * ((bad G (u ∘ some) P (tile t z) s _).card:ℝ) * _ ≤ _ at h'
  rw [h₁] at h'
  simpa only [bad,Function.comp_apply,erase_response G S hh h₀] using h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
