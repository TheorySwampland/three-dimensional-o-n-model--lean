module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Request
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Restore

/-! Choose both endpoint moment functions on each active label before selecting a slot. Only choices on the retained portion of the filter enter the comparison. -/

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

abbrev Values (F : Network.Flow.Frame κ) (a : ℕ → ℝ) (M : ℕ) :=
  ∀ v : Label F.size a M, Words v.tone → ℝ × ℝ

def Slice (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (q p : ℕ → ℤ → Letters A) (b : Book κ)
    (ε B L c : ℝ) (s j : ℕ) (t : F.Tone) (f : Words t → ℝ × ℝ) :=
  ∀ w, Ready ε t j w →
    let W := Survey.panel K (Y j) m (marks b t j w)
    let Q := mean (q s (-(j:ℤ))) W.sites
    let P := mean (p s (-(j:ℤ))) W.sites
    (W.Positive Q ∧ W.Restores Q (f w).1 j B L c) ∧
    (W.Positive P ∧ W.Restores P (f w).2 j B L c)

def Active (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (q p : ℕ → ℤ → Letters A) (b : Book κ)
    (ε B L c : ℝ) (l : Filter ℕ) (Z : ℕ → Network.Table.Map F.Tone) (β : ℝ)
    (D : ℕ) (f : Values F a M) :=
  ∀ᶠ v : Label F.size a M in comap Label.time l,
    (∃ u : Realization b v.tone, Z v.time v.tone = (Layer.load F β v.tone)⁻¹ * u.value ∧
      ∀ w, (f v w).2 = u.point w) ∧
    Slice K Y m q p b ε B L c v.time (depth a D v.time) v.tone (f v)

omit [DecidableEq κ] [Fintype κ] in
theorem choose {P : ∀ v : Label F.size a M, (Words v.tone → ℝ × ℝ) → Prop}
    (h : ∀ᶠ v in comap Label.time l, ∃ f, P v f) :
    ∃ f : Values F a M, ∀ᶠ v in comap Label.time l, P v (f v) := by
  refine ⟨fun v => if he : ∃ f, P v f then he.choose else 0,?_⟩
  filter_upwards [h] with v hv
  rw [dite_eq_left hv]
  exact hv.choose_spec

theorem active (hQ : Endpoints K Y m q l F b P N R ε C B L c)
    (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hP : Endpoint K Y m p l F b a N Z β ε C' B' L' c')
    (hB' : 1 ≤ B') (hL' : 0 ≤ L')
    (hi : Inside l F a P N C M D) (hi' : Inside l F a P N C' M D) :
    ∃ f : Values F a M, Active K Y m q p b ε (max B B') (max L L') (min c c') l Z β D f := by
  unfold Active
  refine choose (F := F) (l := l) (a := a) (M := M) (P := fun v f =>
    (∃ u : Realization b v.tone, Z v.time v.tone = (Layer.load F β v.tone)⁻¹ * u.value ∧
      ∀ w, (f w).2 = u.point w) ∧ Slice K Y m q p b ε (max B B') (max L L') (min c c')
        v.time (depth a D v.time) v.tone f) ?_
  filter_upwards [hi,hi',hP M,tendsto_comap.eventually hQ] with v h₁ h₂ h₃ h₄
  obtain ⟨u,_,hu⟩ := h₄ v.tone h₁.1
  obtain ⟨v',hv',hv⟩ := h₃
  refine ⟨fun w => (u.point w,v'.point w),⟨v',hv',fun _ => rfl⟩,?_⟩
  intro w hw
  obtain ⟨h₀,hz⟩ := hu _ h₁.2 w hw
  obtain ⟨h₀',hz'⟩ := hv _ h₂.2 w hw
  exact ⟨⟨h₀,restore hz hB hL (le_max_left ..) (le_max_left ..) (min_le_left ..)⟩,
    ⟨h₀',restore hz' hB' hL' (le_max_right ..) (le_max_right ..) (min_le_right ..)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
