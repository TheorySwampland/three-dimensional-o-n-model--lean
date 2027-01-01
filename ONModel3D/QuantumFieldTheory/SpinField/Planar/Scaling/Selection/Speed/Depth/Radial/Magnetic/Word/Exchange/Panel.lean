module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Measured

/-! Build all slots from the chosen pair of endpoint values and the original finite series. This choice is independent of the order tested on the graph. -/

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

def line (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (p : ℕ → ℤ → Letters A) (b : Book κ)
    (y : ℕ → X) (D : ℕ) (f : Values F a M) (v : Label F.size a M) (w : Words v.tone) :=
  let j := depth a D v.time
  measured K (Y j) m (marks b v.tone j w) v.time j (p v.time (-(j:ℤ))) (y v.time)
    (f v w).1 (f v w).2

def slots (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (p : ℕ → ℤ → Letters A) (b : Book κ)
    (y : ℕ → X) (U : ℤ → Reference.Expansion ℕ A X) (D : ℕ) (B : ℝ) (f : Values F a M) :
    Contact.Supply F a M :=
  fun v w => (line K Y m p b y D f v w).slot U B

variable {f : Values F a M}
local notation "E" => slots K Y m p b y U D B f
local notation "G" => Profile.sample (fun j => Survey.panel K (Y j) m) U

omit [DecidableEq κ] [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem count (v : Label F.size a M) (w : Words v.tone) :
    (line K Y m p b y D f v w).panel.legs.card = w.card :=
  (Survey.panel_card ..).trans (Contact.marks_length w)

theorem Active.values (h : Active K Y m q p b ε B L c l Z β D f) (hB : 1 ≤ B) :
    ∀ᶠ v : Label F.size a M in comap Label.time l,
      ∃ u : Realization b v.tone, Z v.time v.tone = (Layer.load F β v.tone)⁻¹ * u.value ∧
      ∀ w, Ready ε v.tone (depth a D v.time) w →
        (E v w).series = Contact.probe b G v.time (depth a D v.time) v.tone (y v.time) w ∧
        (E v w).actual = u.point w ∧ 1 ≤ (E v w).cost ∧
        Meet.Graph.Charge (E v w) (8*B) (w.card+1) := by
  filter_upwards [h] with v hv
  obtain ⟨u,hu,hw⟩ := hv.1
  refine ⟨u,hu,fun w _ => ?_⟩
  have ht := (line K Y m p b y D f v w).charge U hB
  rw [count] at ht
  exact ⟨rfl,hw w,ht⟩

local notation "τ" => Request F ε a M D
local notation "Λ" => comap (Request.time (F := F) (ε := ε) (a := a) (B := M) (D := D)) l

def row (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (p : ℕ → ℤ → Letters A) (b : Book κ)
    (y : ℕ → X) (f : Values F a M) (v : Request F ε a M D) :=
  line K Y m p b y D f v.label v.word

local notation "W" => row K Y m p b y f

theorem Active.rows (h : Active K Y m q p b ε B L c l Z β D f)
    (hu : ∀ s i S, base ∘ Profile.test (S := S) U s i = mean (q s i) S)
    :
    ∀ᶠ v : τ in Λ, (W v).Valid U ∧
      (W v).panel.Restores ((W v).input U) (W v).source (depth a D v.time) B L c ∧
      (W v).panel.Restores (W v).output (W v).target (depth a D v.time) B L c := by
  filter_upwards [labels.eventually h] with v hv
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hv.2 _ v.ready
  have he : (W v).input U = mean (q v.time (-(depth a D v.time:ℤ))) (W v).panel.sites :=
    hu _ _ _
  rw [Line.Valid,he]
  exact ⟨⟨ha,hc⟩,hb,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
