module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Record

/-! Every canonical grade is a single mixed experiment along the
original route. After the two adjacent letters, the remaining
private history depends only on the coarser letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics
open Carrier.Tier (Route coarse Masks)
open Carrier.Balance (attach attach_mean extendBy)
open Recovery.Letter (Word)
open History (Stage prior first)
open UniqueCFT.Report (Law)
open Passage.Cover (Canonical)
open scoped Classical

variable {A F U : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {r : Route A F} {s : List (Stage (F × U))}
    {δ : ℝ} {ℓ : ℕ}

structure Link (P : Recovery.Letter.Sensor F 0 ℓ) (K : F → Law U) (a : Stage (F × U)) (δ : ℝ) where
  left : Type
  right : Type
  rest : Type
  [finL : Fintype left]
  [finR : Fintype right]
  [finE : Fintype rest]
  [neL : Nonempty left]
  [neR : Nonempty right]
  [neE : Nonempty rest]
  [mL : MeasurableSpace left]
  [mR : MeasurableSpace right]
  [mE : MeasurableSpace rest]
  [sL : MeasurableSingletonClass left]
  [sR : MeasurableSingletonClass right]
  [sE : MeasurableSingletonClass rest]
  source : Recovery.Letter.Sensor left 0 ℓ
  nextLaw : left → Law right
  tail : right → Law rest
  view : F × U → left × right × rest
  prior : ∀ x y, a.before x y ↔ (view x).2 = (view y).2
  grade : ∀ x y, a.read x y ↔ (view x).1 = (view y).1
  valid : Masks source (coarse source nextLaw) δ
  mean : ∀ σ i f, (attach (P.read σ i) K).mean (f ∘ view) =
    (attach (source.read σ i) (extendBy nextLaw tail)).mean f

namespace Link

attribute [instance] finL finR finE neL neR neE mL mR mE sL sR sE

def only : Law Unit := ⟨fun _ => 1,fun _ => zero_lt_one,by simp⟩

theorem exists_link (h : Canonical A r K s) (P : Recovery.Letter.Sensor F 0 ℓ) (hv : r.Valid P δ) :
    ∀ a ∈ s, Nonempty (Link P K a δ) := by
  induction h with
  | @last F _ _ _ _ K =>
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨⟨F,A,Unit,P,K,fun _ => only,fun x => (x.1,x.2,()),?_,fun _ _ => Iff.rfl,hv,?_⟩⟩
    · intro x y
      simp [History.first]
    intro σ i f
    simp only [attach_mean,extendBy,Function.comp_apply]
    simp [Law.mean,only]
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ K r J s _ ih =>
    change Masks P (coarse P K) δ ∧ r.Valid (coarse P K) δ at hv
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨⟨F,C,U,P,K,J,id,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,hv.1,fun _ _ _ => rfl⟩⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u⟩ := ih (coarse P K) hv.2 b hb
    refine ⟨⟨u.left,u.right,u.rest,u.source,u.nextLaw,u.tail,u.view ∘ Prod.snd,
      fun x y => u.prior x.2 y.2,fun x y => u.grade x.2 y.2,u.valid,?_⟩⟩
    intro σ i f
    rw [← u.mean]
    simp only [attach_mean,extendBy,coarse,Law.bind_mean,Function.comp_apply]

end Link

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
