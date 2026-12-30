module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.ReferenceMass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Track
import Mathlib.Tactic.Ring

/-! Realize the physical update on its specified history alphabet.
The finite charges on that history are the lexicographic mixed charges
up to one additive constant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open UniqueCFT.Report (Law)
open Meet.Reading (Hilbert)
open Schedule (lex)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem Reads.then_read {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {L : ℕ}
    {D : Sensor X 0 L} {P : Sensor Y 0 L} {Q : Sensor Z 0 L}
    {a : X → Y} {b : Y → Z} (h : Reads D P a) (h' : Reads P Q b) :
    Reads D Q (b ∘ a) := fun σ i g => (h σ i (g ∘ b)).trans (h' σ i g)

theorem ledger (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k →
      ∃ d > (0:ℝ), ∃ A > (0:ℝ),
    ∀ {B X : Type} [Fintype B] [Fintype X] [Nonempty B] [Nonempty X]
      [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ} {p : Letters B}
      {O : Sensor B 0 L} {D : Sensor X 0 L} {δ : ℝ}
      (h : Reported ν p O κ δ) (hh : Homogeneous p), δ ≤ δ₀ →
    ∀ {F U : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
      {K : F → Law U} {b : U → B} {r : Route B F} {G : Book F U},
      Track B r K b G → ∀ {P : Sensor F 0 L} {a : X → F × U},
      Reads D (duo P K) a → O = coarse P r.kernel → Suitable r P κ δ →
      ∃ (f : Payment X) (c : ℝ),
        Journey h hh D (b ∘ Prod.snd ∘ a) (2*k) d (r.length*A) f
          P O (Prod.fst ∘ a) (b ∘ Prod.snd ∘ a) (fun z => (r.kernel z).mass) direct ∧
        ∀ (V : Finset Site) (v : Site), v ∈ V → ∀ x,
          f V v x = changeAt G lex (field ν P V) v (a ∘ x) + c := by
  obtain ⟨δ₀,hδ₀,hrise⟩ := single hν
  refine ⟨δ₀,hδ₀,fun κ hκ hκ' k hk => ?_⟩
  obtain ⟨d,hd,A,hA,hrise⟩ := hrise κ hκ hκ' k hk
  refine ⟨d,hd,A,hA,?_⟩
  intro B X _ _ _ _ _ _ L p O D δ h hh hδ F U _ _ _ _ _ _ _ _ K b r G t
  induction t with
  | @last F _ _ _ _ K =>
    intro P a ha ho hp
    change O = coarse P K at ho
    change Regular P K κ δ at hp
    have hg := (grade_last P K).lift ha
    have hx := hrise (hp.stair h (under_last ho)) hh hδ (under_last ho) hg
    rw [through_direct,← ho] at hx
    simp only [Route.kernel,Route.length,Nat.cast_one,one_mul]
    exact ⟨_,referenceCost F B,hx,fun _ _ hv x => bill_change ν P K hv (a ∘ x)⟩
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ J r K b G t ih =>
    intro P a ha ho hp
    change Regular P J κ δ ∧ Suitable r (coarse P J) κ δ at hp
    change O = coarse P (fun f => (J f).bind r.kernel) at ho
    rw [← Tier.coarse_bind] at ho
    have hr := reads_last t.channel (coarse P J)
    rw [← ho] at hr
    have htail := ha.then_read (reads_tail P J K)
    obtain ⟨f,c,hf,he⟩ := ih htail ho hp.2
    have hg := (grade_tail t.channel P J).lift ha
    have hx := hrise (hp.1.stair h (under_channel ho)) hh hδ (under_channel ho) hg
    have hs : ((r.length+1 : ℕ):ℝ)*A = A + r.length*A := by push_cast; ring
    simp only [Route.length,hs]
    refine ⟨_,referenceCost F C + c,hx.add hf (htail.then_read hr) (by omega),?_⟩
    intro V v hv x
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,he V v hv]
    simp only [changeAt,prepend_change,← field_coarse]
    change bill ν P (coarse P J) V v (front (a ∘ x)) + _ = _
    rw [bill_change ν P J hv,add_add_add_comm]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
