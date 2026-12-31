module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Protected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Mixed

/-! Assemble the batch comparison and its single-site tests from
the stopped-letter inequalities. The reference for a box above the
tilt is still the tilted law, while all lower boxes are compared to
their unchanged reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

variable {T Y : Type} [MeasurableSpace Y] {I : Finset T} {F : Slice L I}
    {M : Layout T} {r₀ n : ℕ} {u : Region M L.Index r₀} {f : T → L.State B U → Y}
    {c ε : ℝ}

def batch (hfit : u.Fits (read L.region) (r'.book t))
    (hs : Shared r r' F.after)
    (hp : ∀ i ∈ I, M.pivot ≤ M.level i → r' = r)
    (hw : ∀ z : ↥Z, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hc : 0 ≤ C) (hr : ∀ i ∈ I, reads b (F.marks i) (F.cut i) (f i))
    (ha : Protected F k D) (hd : 0 ≤ δ)
    (he : estimate hν t r r' p k D F.bottom δ χ)
    (ht : exp (C*D.card) * (1+δ) ≤ exp (c*n))
    (hi : ∀ i, ∀ h : i ∈ I, M.level i < M.pivot →
      ∃ (S : Finset ↥Z) (e : ℝ), Nonempty (Protected (F.one i h) k S) ∧
        0 ≤ e ∧ estimate hν t r r' p k S (F.one i h).bottom e χ ∧ exp (C*S.card) - 1 + e ≤ ε) :
    @Replica T L.Index Y (L.letter B U) M r₀ L.region _ _ _ _ _ _ _ u ν
      (r.restart t p k hν).base (r.restart t p k hν).base_prob (p.tilt L b k) f I n c χ ε := by
  refine @Replica.mk T L.Index Y (L.letter B U) M r₀ L.region _ _ _ _ _ _ _ u ν
    (r.restart t p k hν).base (r.restart t p k hν).base_prob (p.tilt L b k) f I n c χ ε
    (r'.book t) hfit (r'.rows t) ?_ ?_
    (transfer (f := vector f I) ha.cut hs ha.covers (F.reads_all hr)
      hc (fun z _ => hw z) hd he) ht
  · intro i h hm
    rw [hp i h hm]
    rfl
  intro i h hm
  obtain ⟨S,e,⟨H⟩,hn,ht,hu⟩ := hi i h hm
  refine ⟨transfer (f := f i) H.cut (hs.mono (F.one_after i h)) H.covers
    ((F.one i h).reads_one (f := f) (mem_singleton_self i) (hr i h))
    hc (fun z _ => hw z) hn ht,hu⟩

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
