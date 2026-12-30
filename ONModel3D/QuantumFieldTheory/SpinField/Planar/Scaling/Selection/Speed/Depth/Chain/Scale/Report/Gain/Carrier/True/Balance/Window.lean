module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Image

/-! Projecting the records to a subregion or to the original reports
preserves the finite laws and their likelihood estimates. -/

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

def output (b : X → B) (x : X) (y : B) : ℝ := if b x = y then 1 else 0

theorem Reads.under (h : Reads D P a) : Tier.Under D P (output a) := by
  refine ⟨fun _ _ => by unfold output; split <;> simp,fun _ => by simp [output],fun σ i y => ?_⟩
  simpa [output,collect,sum_filter] using (h.atom σ i y).symm

theorem Reads.image (h : Reads D P a) (ν : ProbabilityMeasure Ω) (V : Finset Site) :
    Image (field ν D V) (field ν P V) (fun x => a ∘ x) := h.project ν V

theorem reads_first (P : Sensor F 0 L) (K : F → Law C) : Reads (duo P K) P Prod.fst := by
  intro σ i g
  rw [duo_mean]
  simp

theorem reads_last {K : F → Law C} {J : F → Law B} {b : C → B}
    (h : ∀ f (g : B → ℝ), (K f).mean (g ∘ b) = (J f).mean g) (P : Sensor F 0 L) :
    Reads (duo P K) (coarse P J) (b ∘ Prod.snd) := by
  intro σ i g
  rw [duo_mean]
  change _ = ((P.read σ i).bind J).mean g
  rw [Law.bind_mean]
  exact congrArg (P.read σ i).mean (funext fun z => h z g)

theorem image_part [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) {U : Finset Site} (h : U ⊆ V) :
    Image (field ν D V) (field ν D U) (Meet.Reading.project h) := by
  intro y
  simp only [collect,field_entries]
  refine Eq.trans ?_ (Meet.Reading.fiber ((reader D).draw ν).toMeasure h y)
  exact sum_congr (Meet.Reading.same_filter fun _ => Iff.rfl) fun _ _ => rfl

theorem Close.retain {k : ℕ} {M d : ℝ}
    (h : Close (field ν P V) (field ν Q V) k M d) (K : F → Law C) :
    Close (field ν (duo P K) V) (field ν (duo Q K) V) k M d := by
  have he := funext (pair_log (V := V) ν P Q K)
  refine ⟨h.nonneg,fun x => by rw [he]; exact h.uniform _,?_,?_⟩
  · rw [he]
    exact ((reads_first P K).image ν V).moment _ |>.mpr h.left
  · rw [he]
    exact ((reads_first Q K).image ν V).moment _ |>.mpr h.right

theorem field_average (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L)
    (f : (↥V → X) → ℝ) :
    (field ν D V).mean f = ∫ σ, ∑ x, prob D x σ * f x ∂ν.toMeasure := by
  rw [integral_finsetSum _ fun x _ => (prob_integrable ν D x).mul_const _]
  simp only [Law.mean,field,integral_mul_const]

theorem Grade.record {O : Sensor B 0 L} {n : ℕ} [Nonempty X] [Nonempty F] [Nonempty C]
    (h : Grade D P K T a c b) {H : (Site → F × C) → Ω → ℝ}
    (hH : Local n H) :
    Tier.drop D O (output b) n (fun z => H fun i => (a (z i),c (z i))) =
      Tier.drop (duo P K) O (fun z y => T z.2 y) n H := by
  refine Tier.drop_push (fun x => (a x,c x)) (fun σ i y z => ?_) hH
  change _ = (P.read σ i).mass z.1 * (K z.1).mass z.2 * T z.2 y
  rw [← h.atom σ i z.1 z.2 y]
  obtain ⟨u,v⟩ := z
  simp only [output,sum_filter,mul_ite,mul_one,mul_zero,Prod.mk.injEq,ite_and]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
