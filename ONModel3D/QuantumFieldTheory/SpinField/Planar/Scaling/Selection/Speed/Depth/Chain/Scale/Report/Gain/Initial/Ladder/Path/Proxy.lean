module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Lower

/-! The ideal fine letter can include any independent
private noise. For the initial switch the approximation is used on
the twenty-seven children of one elementary cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Recovery.Layer.Band.Tree (combine grouped)
open Carrier.Tier (mix Masks)
open UniqueCFT.Report (Law)
open Ladder.Cross (Layout Ready Outer)
open Degrade (span)
open scoped Classical

variable {A F H B Z : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype F] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {l n M N j q r : ℕ} {m ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : Plan H (volume : Measure (Heights q))} {X : Layout ν ε q r m}
    {P : Sensor F 0 l}

open Lookup.Single (Near)
open Sheet (Projects)

variable {δ : ℝ}

def Alike (δ : ℝ) (P : Sensor F 0 l) (Y : Sensor A 0 l) : Prop :=
  ∃ U : Sensor F 0 l, Same Y U ∧ Near δ P U

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Alike.mono {Y : Sensor A 0 l} (h : Alike δ P Y) (hd : δ ≤ ε) : Alike ε P Y := by
  obtain ⟨U,hu,hv⟩ := h
  exact ⟨U,hu,Near.mono hv hd⟩

theorem alike_noise [Fintype B] {Q : Sensor (F × B) 0 l} {b : Law B}
    (h : Near δ Q (P.pair (Sensor.noise b 0 l))) : Alike δ Q P :=
  ⟨_,fun _ => Matching.noise _ b,h⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Alike.shows {Y : Sensor A 0 l} [Fintype B] {K : B → Law F} {Q : Sensor B 0 l}
    (h : Alike (δ/2) (Carrier.Tier.coarse Q K) Y)
    (hδ : 0 ≤ δ) (hq : Survey.Quiet (δ/2) Q K) : Shows δ Q K Y := by
  obtain ⟨U,hu,hv⟩ := h
  exact Path.shows hδ hq hv hu

variable [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]

set_option synthInstance.maxSize 512 in
theorem Alike.base {Q : Sensor A 0 (combine 1 l)}
    (h : Alike δ P (Draw.grid T ν 0 l r m)) (hd : (box 1).card * δ ≤ X.bottom.δ)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Ready X T)
    (hl : X.D.test.N ≤ l) (hq : Projects ν q r m X.D.test.τ Q) :
    Masks (grouped P 1) Q X.middle.need := by
  have : Nonempty (T.Alphabet (Row q r × Fin 2)) :=
    ((T.partition _).law (F := 0) measurable_const).nonempty
  obtain ⟨U,hu,hv⟩ := h
  intro S
  refine X.bottom.choice (Survey.close (Near.mono (Survey.group hv 1) hd))
    (Survey.close (Near.refl _ X.bottom.positive.le)) S ?_
  have hg : 1 ≤ combine X.D.V.start 1 := Nat.le_add_left _ _
  have hL : X.D.test.N ≤ combine 1 l := hl.trans (Nat.le_add_left _ _)
  exact ((hu.group 1).choice (Same.refl _) S).everywhere
    ((X.D.test.adjacent hν hg X.D.fine hL (ht.grid.projects _ _) hq S).mono (min_le_left _ _))

theorem nearby (ht : Ready X T) {Y : Sensor (T.Alphabet (Row q r × Fin 2)) 0 l}
    (h : Near (X.D.test.τ/2) Y (Draw.grid T ν 0 l r m)) :
    Projects ν q r m X.D.test.τ Y :=
  (Survey.projects h ⟨Draw.Precise.rebuild ht.precise _ _⟩).mono (add_halves _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
