module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Gate

/-! Pick one target realization per active graph. Complete the unused
slots with the same formal and actual words. On every ready request the
slot, including its finite prediction and cost, stays unchanged. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Meet Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {ε K H c β : ℝ} {a : ℕ → ℝ} {B D : ℕ} {l : Filter ℕ}
    {U : Supply F a B} {V : GatesAt F a B}
    {X : Type}
    {p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction}
    {y : ℕ → X} {Z : ℕ → Table.Map F.Tone}

def Chosen (b : Book κ) (p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction)
    (y : ℕ → X) (Z : ℕ → Table.Map F.Tone) (β ε K : ℝ) (D : ℕ)
    (U : Supply F a B) (V : GatesAt F a B) (q : Label F.size a B) : Prop :=
  ∃ r : Realization b q.tone, Z q.time q.tone = (Layer.load F β q.tone)⁻¹ * r.value ∧
    V q = r.gate ∧
    (∀ w, (U q w).series = probe b p q.time (depth a D q.time) q.tone (y q.time) w) ∧
    (∀ w, (U q w).actual = r.point w) ∧
    ∀ w, Ready ε q.tone (depth a D q.time) w →
      1 ≤ (U q w).cost ∧ Graph.Charge (U q w) K (w.card+1)

local notation "L" => comap (Label.time (Λ := F.size) (a := a) (B := B)) l
local notation "R" => comap (Request.time (F := F) (ε := ε) (a := a) (B := B) (D := D)) l

set_option maxHeartbeats 950000 in
theorem choose_target
    (he : ∀ᶠ q in L,
      ∃ r : Realization b q.tone, Z q.time q.tone = (Layer.load F β q.tone)⁻¹ * r.value ∧
      ∀ w, Ready ε q.tone (depth a D q.time) w →
        (U q w).series = probe b p q.time (depth a D q.time) q.tone (y q.time) w ∧
        (U q w).actual = r.point w ∧ 1 ≤ (U q w).cost ∧ Graph.Charge (U q w) K (w.card+1))
    (hg : Graph.Growth R (a ∘ Request.time) (Request.value U))
    (ht : Graph.Transfer R (a ∘ Request.time) (Request.value U) H c D) :
    ∃ (U' : Supply F a B) (V : GatesAt F a B),
      (∀ᶠ q in L, Chosen b p y Z β ε K D U' V q) ∧
      Graph.Growth R (a ∘ Request.time) (Request.value U') ∧
      Graph.Transfer R (a ∘ Request.time) (Request.value U') H c D := by
  let T (q : Label F.size a B) := (Words q.tone → ℝ) × (Gates q.tone → ℝ)
  let P (q : Label F.size a B) (v : T q) :=
    ∃ r : Realization b q.tone, Z q.time q.tone = (Layer.load F β q.tone)⁻¹ * r.value ∧
      v = (r.point,r.gate) ∧
      ∀ w, Ready ε q.tone (depth a D q.time) w →
        (U q w).series = probe b p q.time (depth a D q.time) q.tone (y q.time) w ∧
        (U q w).actual = r.point w ∧ 1 ≤ (U q w).cost ∧ Graph.Charge (U q w) K (w.card+1)
  let v (q : Label F.size a B) := Classical.epsilon (P q)
  have hp : ∀ᶠ q in L, P q (v q) := by
    filter_upwards [he] with q hq
    obtain ⟨r,hr,hw⟩ := hq
    exact Classical.epsilon_spec (show ∃ v, P q v from ⟨_,r,hr,rfl,hw⟩)
  let U' : Supply F a B := fun q w =>
    ⟨probe b p q.time (depth a D q.time) q.tone (y q.time) w,
      (U q w).prediction,(v q).1 w,(U q w).cost⟩
  have eq : ∀ᶠ x in R, x.value U = x.value U' := by
    filter_upwards [tendsto_comap.eventually (eventually_comap.mp hp)] with x hx
    obtain ⟨r,_,hv,h⟩ := hx x.label rfl
    obtain ⟨h₁,h₂,_⟩ := h x.word x.ready
    unfold Request.value U'
    rw [hv,← h₁]
    dsimp only
    rw [← h₂]
  have change (P : ℝ → Graph.Slot → Prop)
      (h : ∀ᶠ x in R, P (a x.time) (x.value U)) :
      ∀ᶠ x in R, P (a x.time) (x.value U') :=
    (h.and eq).mono fun _ hs => hs.2 ▸ hs.1
  refine ⟨U',fun q => (v q).2,?_,hg.transport change,ht.transport change⟩
  filter_upwards [hp] with q hq
  obtain ⟨r,hr,hv,h⟩ := hq
  exact ⟨r,hr,congrArg Prod.snd hv,fun _ => rfl,
    fun w => congrArg (fun v : T q => v.1 w) hv,fun w hw => by
      obtain ⟨_,_,hc,hn⟩ := h w hw
      exact ⟨hc,hn.positive,hn.nonnegative,hn.weight⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
