module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Bill
import Mathlib.Tactic.Ring

/-! A finite sum of paired exchanges. The intermediate alphabets
can be forgotten once their uniform estimates are available. -/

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

/-- A local quantity attached to a position in a finite record. -/
abbrev Payment (X : Type) := ∀ V : Finset Site, Site → (↥V → X) → ℝ

section
variable [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]

def fee (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (a : X → F) (c : X → C) : Payment X :=
  fun V v x => bill ν P (coarse P K) V v fun i => (a (x i),c (x i))

structure Regular (P : Sensor F 0 L) (K : F → Law C) (κ δ : ℝ) : Prop where
  repeated : Repeated L P.read
  fine : Floor P κ
  rough : Floor (coarse P K) κ
  masks : Masks P (coarse P K) δ

omit [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem fee_diff (h : Grade D P K T a c b) (h' : Grade D' Q K T a c b)
    (ν : ProbabilityMeasure Ω) (v : Site) (x : ↥V → X) :
    fee ν P K a c V v x - fee ν Q K a c V v x =
      score (field ν D V) (field ν D' V) (view a c b (earlier v)) x -
      score (field ν D V) (field ν D' V) (view a c b (insert v (earlier v))) x := by
  rw [h.view_score h',h.view_score h']
  unfold fee bill logChange
  rw [Real.log_div ((field _ _ _).positive _).ne' ((field _ _ _).positive _).ne',
    Real.log_div ((field _ _ _).positive _).ne' ((field _ _ _).positive _).ne']
  ring

omit [Fintype X] [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem fee_sum (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (a : X → F) (c : X → C) (x : ↥V → X) :
    ∑ v ∈ V, fee ν P K a c V v x =
      content ν (coarse P K) V (c ∘ x) - content ν P V (a ∘ x) :=
  bill_sum ν P (coarse P K) fun i => (a (x i),c (x i))

end

inductive Item (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (D' : Sensor X 0 L')
    (b : X → B) (κ δ : ℝ) : Payment X → Payment X → Prop
  | mk {F C : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
      {P : Sensor F 0 L} {Q : Sensor F 0 L'} {a : X → F} {c : X → C} {K : F → Law C} {T : C → B → ℝ}
      (h : Grade D P K T a c b) (h' : Grade D' Q K T a c b) (ht : ∀ z, ∑ y, T z y = 1)
      (hp : Regular P K κ δ) (hq : Regular Q K κ δ) :
      Item ν D D' b κ δ (fee ν P K a c) (fee ν Q K a c)

def Total (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (D' : Sensor X 0 L')
    (b : X → B) (κ δ : ℝ) (n : ℕ) (f g : Payment X) : Prop :=
  ∃ u v : Fin n → Payment X, (∀ j, Item ν D D' b κ δ (u j) (v j)) ∧
    f = ∑ j, u j ∧ g = ∑ j, v j

variable {f g u v : Payment X}

theorem Item.swap (h : Item ν D D' b κ δ f g) : Item ν D' D b κ δ g f := by
  cases h with
  | mk h h' ht hp hq => exact .mk h' h ht hq hp

theorem Total.swap (h : Total ν D D' b κ δ n f g) : Total ν D' D b κ δ n g f := by
  obtain ⟨u,v,h,hf,hg⟩ := h
  exact ⟨v,u,fun j => (h j).swap,hg,hf⟩

theorem Item.total (h : Item ν D D' b κ δ f g) : Total ν D D' b κ δ 1 f g :=
  ⟨fun _ => f,fun _ => g,fun _ => h,by simp,by simp⟩

theorem Total.cons (h : Total ν D D' b κ δ n f g) (e : Item ν D D' b κ δ u v) :
    Total ν D D' b κ δ (n+1) (u+f) (v+g) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  refine ⟨Fin.cons u x,Fin.cons v y,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => simpa using h i
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
