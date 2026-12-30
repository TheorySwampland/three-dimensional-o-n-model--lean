module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Cross

/-! Keep the whole list of intermediate letters in one positive kernel.
For each mask, record the sum of the intermediate log probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

/-- The two sets specify the observed region and the fine mask. -/
abbrev Book (F U : Type) [Fintype F] :=
  ∀ V : Finset Site, Law (↥V → F) → (↥V → F × U) → Finset Site → Finset Site → ℝ

def page (K : F → Law C) : Book F C :=
  fun _ p x W S => log (restrictedMass p K (Prod.fst ∘ x) (Prod.snd ∘ x) W S)

def prepend (K : F → Law C) (G : Book C U) : Book F (C × U) :=
  fun V p x W => page K V p (front x) W + G V (p.bind (batch K)) (Prod.snd ∘ x) W

inductive Track (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    ∀ {F U : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U],
      Route A F → (F → Law U) → (U → A) → Book F U → Prop
  | last {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      (K : F → Law A) : Track A (.last K) K id (page K)
  | next {F C U : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
      [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
      (K : F → Law C) {r : Route A C} {J : C → Law U} {b : U → A} {G : Book C U}
      (h : Track A r J b G) : Track A (.next K r) (extendBy K J) (b ∘ Prod.snd) (prepend K G)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem tracked (r : Route A F) : ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U)
    (_ : MeasurableSpace U) (_ : MeasurableSingletonClass U) (J : F → Law U) (b : U → A)
    (G : Book F U), Track A r J b G := by
  induction r with
  | last K => exact ⟨_,_,_,_,_,_,_,_,.last K⟩
  | next K r ih =>
    obtain ⟨U,_,_,_,_,J,b,G,h⟩ := ih
    exact ⟨_,_,_,_,_,_,_,_,.next K h⟩

theorem Track.channel (t : Track A r K b G) (f : F) (g : A → ℝ) :
    (K f).mean (g ∘ b) = (r.kernel f).mean g := by
  induction t with
  | last => rfl
  | next K h ih =>
    rw [extendBy,attach_mean,Route.kernel,Law.bind_mean]
    exact congrArg (K f).mean (funext fun z => ih z)

theorem Track.image (t : Track A r K b G) (p : Law (↥V → F)) :
    Image (tape p K) (p.bind (batch r.kernel)) (lastWord b) :=
  terminal_image t.channel p

theorem Schedule.change_add (μ : Schedule) (V : Finset Site) (v : Site) (R S : Finset Site → ℝ) :
    μ.change V v (R+S) = μ.change V v R + μ.change V v S := by
  unfold Schedule.change
  rw [← map_add]
  exact congrArg (μ.mean V v) (funext fun _ => add_sub_add_comm ..)

omit [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
  [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem prepend_change (μ : Schedule) (v : Site) (p : Law (↥V → F)) (K : F → Law C) (G : Book C U)
    (x : ↥V → F × C × U) (W : Finset Site) :
    μ.change W v (prepend K G V p x W) =
      μ.change W v (page K V p (front x) W) +
      μ.change W v (G V (p.bind (batch K)) (Prod.snd ∘ x) W) :=
  μ.change_add _ _ _ _

omit [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F] in
theorem page_change (μ : Schedule) (v : Site) (p : Law (↥V → F)) (K : F → Law C)
    (x : ↥V → F × C) :
    μ.change V v (page K V p x V) = exchange μ v p K (Prod.fst ∘ x) (Prod.snd ∘ x) :=
  restrictedExchange_all μ v p K _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
