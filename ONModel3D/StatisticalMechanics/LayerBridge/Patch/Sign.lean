module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Monotone
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Envelope

/-! Sign expectations between the same two extreme boundary conditions,
os/vector/patch.md, lines 41–45. The boundary amplitude in the upper
test is one even when the actual exterior amplitudes are smaller. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (Assignment)
open Amplitude (prob prob_pos sum_prob)
open Replacement (Below signAt reverse)
open scoped unitInterval

variable {D T Λ : Finset Site} {β : ℝ} {z y : Site → ℝ}

def plus (β : ℝ) (D : Finset Site) (z : Site → ℝ) (x : Site) : ℝ :=
  ∑ b : Assignment D, signAt b x * prob β (withExterior D z 1) b

def mean (β : ℝ) (D : Finset Site) (z : Site → ℝ) (F : Assignment D → ℝ) : ℝ :=
  ∑ b, F b * prob β z b

theorem prob_between (hβ : 0 ≤ β) (hi : ∀ x ∈ D, 0 ≤ z x ∧ z x = y x)
    (ho : ∀ x ∉ D, |y x| ≤ 1) :
    let p := fun b : Assignment D => prob β (withExterior D z 1) b
    Below (p ∘ reverse) (fun b => prob β y b) ∧ Below (fun b => prob β y b) p := by
  intro p
  have he : p ∘ reverse = fun b : Assignment D => prob β (withExterior D z (-1)) b :=
    funext fun b => (prob_neg β D z b).symm
  rw [he]
  constructor
  · exact prob_order hβ (fun x hx => by simpa [withExterior,hx] using hi x hx)
      (fun x hx => by simpa [withExterior,hx] using (abs_le.mp (ho x hx)).1)
  · refine prob_order hβ (fun x hx => ?_) (fun x hx => ?_)
    · rw [withExterior,ite_eq_left hx,(hi x hx).2]
      exact ⟨(hi x hx).2 ▸ (hi x hx).1,rfl⟩
    · simpa [withExterior,hx] using (abs_le.mp (ho x hx)).2

theorem sign_oscillation (hβ : 0 ≤ β) (hT : T ⊆ D)
    (hi : ∀ x ∈ D, 0 ≤ z x ∧ z x = y x)
    (ho : ∀ x ∉ D, |z x| ≤ 1) (ho' : ∀ x ∉ D, |y x| ≤ 1)
    (F : Assignment D → ℝ) (hF : ∀ i : ↥D, ∀ b c : Assignment D,
      (∀ j, j ≠ i → b j = c j) → |F b - F c| ≤ if i.val ∈ T then (2:ℝ) else 0) :
    |mean β D z F - mean β D y F| ≤ 2 * ∑ x ∈ T, plus β D z x := by
  have hp := prob_between hβ (z := z) (y := z) (fun x hx => ⟨(hi x hx).1,rfl⟩) ho
  have hq := prob_between hβ hi ho'
  exact abs_sign_le hT hp.1 hp.2 hq.1 hq.2 F hF

theorem sign_free (hβ : 0 ≤ β) (hT : T ⊆ D) (hi : ∀ x ∈ D, 0 ≤ z x)
    (ho : ∀ x ∉ D, |z x| ≤ 1) (F : Assignment D → ℝ) (hF : ∀ i : ↥D,
      ∀ b c : Assignment D, (∀ j, j ≠ i → b j = c j) →
        |F b - F c| ≤ if i.val ∈ T then (2:ℝ) else 0) :
    |mean β D z F - mean β D (withExterior D z 0) F| ≤ 2 * ∑ x ∈ T, plus β D z x :=
  sign_oscillation hβ hT (fun x hx => ⟨hi x hx,by simp [withExterior,hx]⟩) ho
    (fun x hx => by simp [withExterior,hx]) F hF

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
