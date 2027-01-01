module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Length

/-! Pass from a physical estimate on all allowed layers and tones to a uniform estimate on the moving filter of ready words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Network.Flow.Mark (Book)
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open Meet.Weight (Room)
open Contact (Realization Words Label Request marks Endpoints)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [MeasurableSpace A] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Network.Flow.Frame κ} {r : ℕ} {K : Channel r A}
    {Y : ℕ → Signal.Mark → ℕ × Finset Site} {m : Fin 2 → A → ℝ}
    {p q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {l : Filter ℕ} {a P : ℕ → ℝ} {N : ℕ → ℕ} {y : ℕ → X}
    {R : ℕ → F.Tone → ℝ} {Z : ℕ → Network.Table.Map F.Tone}
    {β ε C C' B L c B' L' c' γ : ℝ} {D M : ℕ}

local notation "τ" => Request F ε a M D
local notation "Λ" => comap (Request.time (F := F) (ε := ε) (a := a) (B := M) (D := D)) l

omit [Fintype κ] [DecidableEq κ] in
theorem visit : Tendsto (Request.time : τ → ℕ) Λ l := tendsto_comap

omit [Fintype κ] [DecidableEq κ] in
theorem labels : Tendsto (Request.label : τ → Label F.size a M) Λ (comap Label.time l) :=
  tendsto_comap_iff.mpr visit

omit [Fintype κ] [DecidableEq κ] in
theorem scale (ha : PositiveScale l a) : PositiveScale Λ (a ∘ Request.time) :=
  ⟨visit.eventually ha.pos,ha.zero.comp visit⟩

omit [DecidableEq κ] in
theorem length (l : Filter ℕ) (a : ℕ → ℝ) (he : 0 < ε) (F : Network.Flow.Frame κ) (M : ℕ) :
    ∃ H ≥ (0:ℝ), ∀ D, ∀ᶠ v : Request F ε a M D in comap Request.time l,
      (v.word.card:ℝ) ≤ H * window a v.time := by
  obtain ⟨L,hL,hh⟩ := Magnetic.Word.Geometry.length he F
  have hn := zero_le_one.trans hL
  refine ⟨L*M,by positivity,fun _ => Eventually.of_forall fun v => ?_⟩
  rw [mul_assoc]
  exact (hh _ _ _ v.ready).trans (mul_le_mul_of_nonneg_left v.label.active hn)

def Inside (l : Filter ℕ) (F : Network.Flow.Frame κ) (a P : ℕ → ℝ)
    (N : ℕ → ℕ) (C : ℝ) (M D : ℕ) : Prop :=
  ∀ᶠ v : Label F.size a M in comap Label.time l,
    F.size v.tone ≤ P v.time ∧
      depth a D v.time ∈ Icc (Meet.Weight.start C (F.size v.tone)) (N v.time)

omit [Fintype κ] [DecidableEq κ] in
theorem inside (ha : PositiveScale l a) (hR : Room l a P N) (hC : 1 ≤ C)
    (F : Network.Flow.Frame κ) (M : ℕ) :
    ∀ᶠ D in atTop, Inside l F a P N C M D := by
  filter_upwards [Meet.Weight.valid hC ha M] with D hd
  filter_upwards [tendsto_comap.eventually ((hR.graphs M).and (hd.and (hR.interior D)))]
    with v hv
  exact ⟨v.active.trans hv.1,mem_Icc.mpr ⟨hv.2.1 _ v.active,hv.2.2⟩⟩

omit [Fintype κ] [DecidableEq κ] in
theorem Inside.at_word (h : Inside l F a P N C M D)
    {G : ℕ → ∀ t : F.Tone, ℕ → Words t → Prop}
    (hg : ∀ᶠ s in l, ∀ t, F.size t ≤ P s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
      ∀ w, Ready ε t j w → G s t j w) :
    ∀ᶠ v : τ in Λ, G v.time v.label.tone (depth a D v.time) v.word := by
  filter_upwards [labels.eventually h,visit.eventually hg] with v hs ht
  exact ht _ hs.1 _ hs.2 _ v.ready

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
