module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Walk

/-! Retain every intermediate letter. The auxiliary letter has strictly
positive probability, and one kernel works for all input sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open scoped Classical

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}

def attach (p : Law C) (J : C → Law W) : Law (C × W) where
  mass z := p.mass z.1 * (J z.1).mass z.2
  positive z := mul_pos (p.positive _) ((J _).positive _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

theorem attach_mean (p : Law C) (J : C → Law W) (g : C × W → ℝ) :
    (attach p J).mean g = p.mean fun z => (J z).mean fun w => g (z,w) := by
  rw [Law.mean,Fintype.sum_prod_type]
  simp only [Law.mean,attach,mul_sum,mul_assoc]

theorem reads_tail (P : Sensor F 0 L) (K : F → Law C) (J : C → Law W) :
    Reads (duo P fun f => attach (K f) J) (duo (coarse P K) J) Prod.snd := by
  intro σ i g
  rw [duo_mean,duo_mean]
  change _ = ((P.read σ i).bind K).mean _
  rw [Law.bind_mean]
  simp only [attach_mean]

theorem grade_tail {J : C → Law W} {b : W → B} {H : C → Law B}
    (h : ∀ z (g : B → ℝ), (J z).mean (g ∘ b) = (H z).mean g)
    (P : Sensor F 0 L) (K : F → Law C) :
    Grade (duo P fun f => attach (K f) J) P K (fun z => (H z).mass)
      Prod.fst (Prod.fst ∘ Prod.snd) (b ∘ Prod.snd ∘ Prod.snd) := by
  intro σ i g
  rw [duo_mean]
  refine congrArg (P.read σ i).mean (funext fun f => ?_)
  rw [attach_mean]
  exact congrArg (K f).mean (funext fun z => h z (g f z))

theorem grade_last (P : Sensor F 0 L) (K : F → Law B) :
    Grade (duo P K) P K (fun z y => if z = y then 1 else 0) Prod.fst Prod.snd Prod.snd := by
  intro σ i g
  rw [duo_mean]
  simp

variable [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]

theorem realize (r : Route B F) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (_ : MeasurableSpace U) (_ : MeasurableSingletonClass U)
      (J : F → Law U) (b : U → B),
      (∀ f (g : B → ℝ), (J f).mean (g ∘ b) = (r.kernel f).mean g) ∧
      ∀ {L L' : ℕ} (P : Sensor F 0 L) (Q : Sensor F 0 L'),
        Walk (duo P J) (duo Q J) (b ∘ Prod.snd) P Q Prod.fst r := by
  induction r with
  | @last F _ _ _ _ K =>
    exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,K,id,fun _ _ => rfl,
      fun P Q => .last (grade_last P K) (grade_last Q K)⟩
  | @next F C _ _ _ _ _ _ _ _ K r ih =>
    obtain ⟨U,_,_,_,_,J,b,he,hw⟩ := ih
    refine ⟨C × U,inferInstance,inferInstance,inferInstance,inferInstance,fun f => attach (K f) J,
      b ∘ Prod.snd,?_,?_⟩
    · intro f g
      rw [attach_mean]
      change _ = ((K f).bind r.kernel).mean g
      rw [Law.bind_mean]
      exact congrArg (K f).mean (funext fun z => he z g)
    · intro L L' P Q
      exact .next (grade_tail he P K) (grade_tail he Q K)
        ((hw (coarse P K) (coarse Q K)).lift (reads_tail P K J) (reads_tail Q K J))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
