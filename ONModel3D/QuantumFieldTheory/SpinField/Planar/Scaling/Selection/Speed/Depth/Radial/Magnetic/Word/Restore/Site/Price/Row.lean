module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Positive

/-! The stationary row is normalized even when no legs are queried. Its exponent is uniformly bounded on the retained labels. -/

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

variable {f : Values F a M}
local notation "E" => slots K Y m p b y U D B f
local notation "G" => Profile.sample (fun j => Survey.panel K (Y j) m) U

theorem PricedActive.values (h : PricedActive K Y m q p b ε B L c l Z β D f) (hB : 1 ≤ B) :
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
local notation "W" => row K Y m p b y f

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem row_mass [MeasurableSingletonClass A] (v : τ) :
    ∑ o ∈ (W v).panel.atoms, (W v).output ((W v).panel.joint o) ≤ 1 :=
  (Survey.complete_sum K (Y (depth a D v.time)) (marks b v.label.tone (depth a D v.time) v.word)
    (p v.time (-(depth a D v.time:ℤ)))).le

theorem PricedActive.rows (h : PricedActive K Y m q p b ε B L c l Z β D f)
    (hu : ∀ s i S, base ∘ Profile.test (S := S) U s i = mean (q s i) S)
    (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ∀ᶠ v : τ in Λ, (W v).Valid U ∧
      (W v).panel.Restores ((W v).input U) (W v).source (depth a D v.time) B L c ∧
      (W v).panel.Priced (W v).output (W v).target (depth a D v.time) B L c
        (exp ((B*M) * window a v.time)) := by
  filter_upwards [labels.eventually h] with v hv
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hv.2 _ v.ready
  have he : (W v).input U = mean (q v.time (-(depth a D v.time:ℤ))) (W v).panel.sites :=
    hu _ _ _
  rw [Line.Valid,he]
  refine ⟨⟨ha,hc⟩,hb,raise_price hd hB hL le_rfl le_rfl le_rfl ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left v.label.active (zero_le_one.trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
