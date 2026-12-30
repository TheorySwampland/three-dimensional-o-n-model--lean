module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Payment
import Mathlib.Tactic.Ring

/-! The exact sum over a region recovers its conditional likelihood.
Each site's contribution has quadratic drift given the final record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Tier (Masks Stair earlier)
open Recovery.Letter.Restart (Repeated)
variable {κ δ : ℝ} {n k : ℕ}

variable {f g : Payment X} {O : Sensor B 0 L} {O' : Sensor B 0 L'} {M d : ℝ}

def Pays (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (O : Sensor B 0 L)
    (a : X → F) (b : X → B) (f : Payment X) : Prop :=
  ∀ (V : Finset Site) (x : ↥V → X), ∑ v ∈ V, f V v x =
    content ν O V (b ∘ x) - content ν P V (a ∘ x)

omit [Fintype X] in
theorem fee_pays [Nonempty F] [Nonempty C] (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L)
    (K : F → Law C) (a : X → F) (c : X → C) :
    Pays ν P (coarse P K) a c (fee ν P K a c) := fun _ _ => fee_sum ..

omit [Fintype X] in
theorem Pays.add {R : Sensor C 0 L} (h : Pays ν P R a c f) (h' : Pays ν R O c b g) :
    Pays ν P O a b (f+g) := by
  intro V x
  simp only [Pi.add_apply,sum_add_distrib,h V x,h' V x]
  ring

theorem Pays.innovation (h : Pays ν P O a b f) (h' : Pays ν Q O' a b g)
    (ho : Reads D O b) (ho' : Reads D' O' b)
    (hx : ∀ x : ↥V → X, logChange (field ν D V) (field ν D' V) x =
      logChange (field ν P V) (field ν Q V) (a ∘ x)) (x : ↥V → X) :
    innovation (field ν D V) (field ν D' V) (fun z => b ∘ z) x =
      ∑ v ∈ V, (g V v x - f V v x) := by
  rw [sum_sub_distrib,h V x,h' V x,Balance.innovation,hx,score,weight,weight,ho.project,ho'.project]
  change logChange (field ν P V) (field ν Q V) (a ∘ x) - logChange (field ν O V) (field ν O' V) (b ∘ x) = _
  rw [← content_diff,← content_diff]
  ring

private theorem Item.keys (h : Item ν D D' b κ δ f g) (V : Finset Site) (v : Site) :
    ∃ (I I' : Type) (u : (↥V → X) → I) (w : (↥V → X) → I'),
      Sees u (fun z => b ∘ z) ∧ Sees w (fun z => b ∘ z) ∧
      ∀ x, f V v x - g V v x =
        score (field ν D V) (field ν D' V) u x - score (field ν D V) (field ν D' V) w x := by
  cases h with
  | @mk F C _ _ _ _ _ _ _ _ P Q a c K T ha ha' _ _ _ =>
    exact ⟨_,_,_,_,sees_output a c b (earlier v) V,sees_output a c b (insert v (earlier v)) V,
      fun x => fee_diff ha ha' ν v x⟩

omit [Fintype X] in
theorem payment_sum {I : Type} (s : Finset I) (u : I → Payment X) (v : Site) (x : ↥V → X) :
    (∑ j ∈ s, u j) V v x = ∑ j ∈ s, u j V v x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,Pi.add_apply,Pi.add_apply,Pi.add_apply,ih]

theorem Total.drift (h : Total ν D D' b κ δ n f g)
    (hd : Close (field ν D V) (field ν D' V) k M d) (hk : 0 < k) (v : Site) :
    Moment (field ν D V) k (n * (4 * charge M d))
      (expect (field ν D V) (fun z => b ∘ z) (fun x => f V v x - g V v x)) := by
  obtain ⟨s,t,h,rfl,rfl⟩ := h
  let H := fun j x => s j V v x - t j V v x
  have he : (fun x => (∑ j, s j) V v x - (∑ j, t j) V v x) = fun x => ∑ j, H j x := by
    simp only [H,payment_sum,sum_sub_distrib]
  have hs : ((univ : Finset (Fin n)).card:ℝ) = n := by simp
  rw [he,← hs]
  exact hd.increments hk univ H fun j _ => (h j).keys V v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
