module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Gate

/-! First integrate all entries against their signed templates. Invert
only the resulting finite matrices, keeping a single rate for every
position on every graph. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.GateRequest

open Filter Meet Network
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {ε M H c : ℝ} {a : ℕ → ℝ} {B D : ℕ} {l : Filter ℕ}
    {U : Supply F a B} {V : GatesAt F a B}

local notation "L" => comap (time (F := F) (b := b) (ε := ε) (a := a) (B := B) (D := D)) l
local notation "R" => comap (Request.time (F := F) (ε := ε) (a := a) (B := B) (D := D)) l

set_option maxHeartbeats 750000 in
theorem transfer (ha : PositiveScale l a) (hM : 0 < M)
    (hr : ∀ᶠ v in L, (system U V v).Regular M)
    (hb : ∀ᶠ v in L, ∀ i j, (average U i j v).Bounded M)
    (hg : Graph.Growth R (a ∘ Request.time) (Request.value U))
    (ht : Graph.Transfer R (a ∘ Request.time) (Request.value U) H c D) :
    Graph.Transfer L (a ∘ time) (value U V M) (H+1+1) c D := by
  have h₀ : PositiveScale L (a ∘ time) :=
    ⟨tendsto_comap.eventually ha.pos,ha.zero.comp tendsto_comap⟩
  have he (i j : κ) :
      Graph.Growth L (a ∘ time) (fun v => (system U V v).entry M i j) ∧
      Graph.Transfer L (a ∘ time) (fun v => (system U V v).entry M i j) (H+1) c D := by
    let A : GateRequest F b ε a B D → Graph.Average := average U i j
    have hm : ∀ᶠ v in L, (A v).Bounded M ∧ (A v).slot M = (system U V v).entry M i j :=
      hb.mono fun v hv => ⟨hv i j,Cut.Wall.entry_average ..⟩
    have hp : Graph.Growth (comap Sigma.fst L) (fun s => a s.1.time) (Graph.sample A) :=
      hg.transport (sampled U i j)
    have hq : Graph.Transfer (comap Sigma.fst L) (fun s => a s.1.time) (Graph.sample A) H c D :=
      ht.transport (sampled U i j)
    exact ⟨Graph.integral_growth hm hp,Graph.integral_transfer h₀ hm hp hq⟩
  exact Graph.Template.transfer h₀ hM hr (fun i j => (he i j).1) (fun i j => (he i j).2) row col

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.GateRequest
