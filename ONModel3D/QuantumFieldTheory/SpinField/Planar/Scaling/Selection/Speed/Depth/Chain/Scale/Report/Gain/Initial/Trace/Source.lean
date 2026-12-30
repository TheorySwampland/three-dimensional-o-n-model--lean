module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Screen

/-! Decompose an approximated cascade into private channels. The same sensor family certifies screening and physical approximation of each intermediate pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {F B C : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {ν : ProbabilityMeasure Ω} {p : Letters F} {q : Letters B}
    {η E : ℝ} {h : ℕ}

def Physical (ν : ProbabilityMeasure Ω) (p : Letters F) : Prop :=
  ∃ (I : Type) (f : Filter I), f.NeBot ∧ ∃ (L : I → ℕ) (P : ∀ i, Sensor F 0 (L i)),
    Approaches f (fun i => signalLaw ν (P i)) p

def Source (ν : ProbabilityMeasure Ω) (r : Route B F) (η : ℝ) (p : Letters F) (q : Letters B) : Prop :=
  ∃ (I : Type) (f : Filter I), f.NeBot ∧ ∃ (L : I → ℕ) (P : ∀ i, Sensor F 0 (L i)),
    (∀ᶠ i in f, Repeated (L i) (P i).read ∧ r.Valid (P i) η) ∧
    Approaches f (fun i => signalLaw ν (P i)) p ∧
    Approaches f (fun i => signalLaw ν (coarse (P i) r.kernel)) q

structure Step (ν : ProbabilityMeasure Ω) (K : F → Law B) (p : Letters F)
    (z : Letters (F × B)) (q : Letters B) (h : ℕ) (E : ℝ) : Prop where
  link : Link K p z q
  physical : Physical ν z
  fees : Fees z h (Fintype.card F * (2*E))

private theorem hop {I : Type} {f : Filter I} [f.NeBot] {L : I → ℕ} {P : ∀ i, Sensor F 0 (L i)}
    (hs : Screening ν η h E) (hp : Strict p)
    (ha : Approaches f (fun i => signalLaw ν (P i)) p) (K : F → Law B)
    (hv : ∀ᶠ i in f, Repeated (L i) (P i).read ∧ Masks (P i) (coarse (P i) K) η) :
    ∃ (z : Letters (F × B)) (x : Letters B), Step ν K p z x h E ∧
      Approaches f (fun i => signalLaw ν (coarse (P i) K)) x := by
  obtain ⟨z,x,hl,hz,hx⟩ := ha.link K
  refine ⟨z,x,⟨hl,⟨I,f,inferInstance,L,fun i => duo (P i) K,hz⟩,?_⟩,hx⟩
  exact hz.fees (hl.strict hp) (hv.mono fun i hi => hs (P i) K hi.1 hi.2)

theorem Source.last {K : F → Law B} (w : Source ν (.last K) η p q)
    (hs : Screening ν η h E) (hp : Strict p) :
    ∃ z : Letters (F × B), Step ν K p z q h E := by
  obtain ⟨I,f,hf,L,P,hv,ha,hb⟩ := w
  let _ : f.NeBot := hf
  obtain ⟨z,x,hz,hx⟩ := hop hs hp ha K hv
  have he : x = q := hx.unique hb
  exact ⟨z,he ▸ hz⟩

theorem Source.next {K : F → Law C} {r : Route B C} (w : Source ν (.next K r) η p q)
    (hs : Screening ν η h E) (hp : Strict p) :
    ∃ (z : Letters (F × C)) (x : Letters C), Step ν K p z x h E ∧ Source ν r η x q := by
  obtain ⟨I,f,hf,L,P,hv,ha,hb⟩ := w
  let _ : f.NeBot := hf
  change ∀ᶠ i in f, Repeated (L i) (P i).read ∧ Masks (P i) (coarse (P i) K) η ∧
    r.Valid (coarse (P i) K) η at hv
  obtain ⟨z,x,hz,hx⟩ := hop hs hp ha K (hv.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
  refine ⟨z,x,hz,I,f,hf,L,fun i => coarse (P i) K,?_,hx,?_⟩
  · exact hv.mono fun _ hi => ⟨Carrier.Tier.coarse_repeated hi.1 K,hi.2.2⟩
  simp_rw [Carrier.Tier.coarse_bind]
  exact hb

theorem Step.bound {K : F → Law B} {z : Letters (F × B)} {ε : ℝ} (w : Step ν K p z q h E)
    (hc : (Fintype.card F:ℝ) * (2*E) ≤ ε) : Fees z h ε :=
  fun S U i hU hi hs => (w.fees S U i hU hi hs).trans hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
