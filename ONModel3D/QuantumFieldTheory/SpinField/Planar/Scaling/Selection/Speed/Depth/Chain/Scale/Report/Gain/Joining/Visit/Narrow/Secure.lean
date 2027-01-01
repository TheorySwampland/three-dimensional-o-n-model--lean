module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Preview
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Chosen

/-! The two exact equations come from different realizations. The
formal matrix is based at the source and the predicted one approximates
the target, using all the ordinary words of that same target. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.GateRequest

open Filter Meet Real Network
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {ε K M H c β T : ℝ} {a : ℕ → ℝ} {B D n : ℕ} {l : Filter ℕ}
    {U : Supply F a B} {V : GatesAt F a B}
    {X : Type}
    {p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction}
    {y : ℕ → X} {Z : ℕ → Table.Map F.Tone}

local notation "L" => comap (time (F := F) (b := b) (ε := ε) (a := a) (B := B) (D := D)) l
local notation "R" => comap (Request.time (F := F) (ε := ε) (a := a) (B := B) (D := D)) l

set_option maxHeartbeats 1200000 in
theorem secure (ha : PositiveScale l a) (hK : 1 ≤ K) (hM : 4 ≤ M)
    (hb : ∀ t : F.Tone, (b.scheme (form t)).Bounded n T)
    (hm : Cut.Wall.cost n T K ≤ M)
    (hsmall : ∀ᶠ s in l, exp (H * window a s - c * depth a D s) * Cut.Wall.feeAt κ n T 1 ≤ 1)
    (hi : ∀ᶠ q : Label F.size a B in comap Label.time l,
      Preview b q.tone ε (depth a D q.time) (probe b p q.time (depth a D q.time) q.tone (y q.time)))
    (hu : ∀ᶠ q in comap Label.time l, Chosen b p y Z β ε K D U V q)
    (hg : Graph.Growth R (a ∘ Request.time) (Request.value U))
    (ht : Graph.Transfer R (a ∘ Request.time) (Request.value U) H c D) :
    Graph.Transfer L (a ∘ time) (value U V M) (H+1+1) c D := by
  have he : ∀ᶠ v in L, (system U V v).Regular M ∧ ∀ i j, (average U i j v).Bounded M := by
    have hs := (eventually_comap.mp (hi.and hu)).and ((eventually_comap.mp ht.stationary).and hsmall)
    filter_upwards [tendsto_comap.eventually hs] with v hv
    obtain ⟨⟨_,hp⟩,r,_,hv',hf,ha',hc⟩ := hv.1 v.label rfl
    have hw := hb v.label.tone v.chain v.level v.active
    have hs : v.block.Stable (fun w => (U v.label w).series) := by
      rw [funext hf]
      exact hp _ _ v.active v.checks
    have he : v.block.Exact (fun w => (U v.label w).actual)
        (Matrix.of fun x y => V v.label (v.chain,v.level,x,y)) := by
      rw [funext ha',hv']
      exact r.exact _ _ v.active
    refine ⟨he.regular (u := U v.label) hs hw (exp_pos _).le ?_ hv.2.2 hM,
      fun i j => hw.average hK hm (fun x y z => hc _ (v.checks x y z)) i j⟩
    exact fun i j z => (hv.2.1 ⟨v.label,_,v.checks i j z⟩ rfl).2
  exact transfer ha (lt_of_lt_of_le (by norm_num) hM) (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2) hg ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.GateRequest
