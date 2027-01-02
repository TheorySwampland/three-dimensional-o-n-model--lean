module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Slice
import Mathlib.Tactic.Positivity

/-! Choose the two values on one set of active labels. The stationary allowance grows with the common bound and the tone expense. -/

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

def PricedSlice (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (q p : ℕ → ℤ → Letters A) (b : Book κ)
    (ε B L c : ℝ) (s j : ℕ) (t : F.Tone) (f : Words t → ℝ × ℝ) :=
  ∀ w, Ready ε t j w →
    let W := Survey.panel K (Y j) m (marks b t j w)
    let Q := mean (q s (-(j:ℤ))) W.sites
    let P := mean (p s (-(j:ℤ))) W.sites
    (W.Positive Q ∧ W.Restores Q (f w).1 j B L c) ∧
    (W.Positive P ∧ W.Priced P (f w).2 j B L c (exp (B * F.size t)))

def PricedActive (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (q p : ℕ → ℤ → Letters A) (b : Book κ)
    (ε B L c : ℝ) (l : Filter ℕ) (Z : ℕ → Network.Table.Map F.Tone) (β : ℝ)
    (D : ℕ) (f : Values F a M) :=
  ∀ᶠ v : Label F.size a M in comap Label.time l,
    (∃ u : Realization b v.tone, Z v.time v.tone = (Layer.load F β v.tone)⁻¹ * u.value ∧
      ∀ w, (f v w).2 = u.point w) ∧
    PricedSlice K Y m q p b ε B L c v.time (depth a D v.time) v.tone (f v)

omit [Fintype A] [MeasurableSpace A] in
theorem raise_price {T : Panel A} {u : T.Test → ℝ} {z E E' : ℝ} {j : ℕ}
    (h : T.Priced u z j B L c (exp E)) (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hb : B ≤ B') (hl : L ≤ L') (hc : c' ≤ c) (he : E ≤ E') :
    T.Priced u z j B' L' c' (exp E') := by
  have hh := zero_le_one.trans hB
  have hh' := hh.trans hb
  have hl' := hL.trans hl
  constructor
  · exact h.whole.trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
  refine h.total.trans ?_
  gcongr

theorem priced_active (hQ : Endpoints K Y m q l F b P N R ε C B L c)
    (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hP : PricedEndpoint K Y m p l F b a N Z β ε C' B' L' c')
    (hB' : 1 ≤ B') (hL' : 0 ≤ L')
    (hi : Inside l F a P N C M D) (hi' : Inside l F a P N C' M D) :
    ∃ f : Values F a M, PricedActive K Y m q p b ε (max B B') (max L L') (min c c') l Z β D f := by
  unfold PricedActive
  refine choose (F := F) (l := l) (a := a) (M := M) (P := fun v f =>
    (∃ u : Realization b v.tone, Z v.time v.tone = (Layer.load F β v.tone)⁻¹ * u.value ∧
      ∀ w, (f w).2 = u.point w) ∧ PricedSlice K Y m q p b ε (max B B') (max L L') (min c c')
        v.time (depth a D v.time) v.tone f) ?_
  filter_upwards [hi,hi',hP M,tendsto_comap.eventually hQ] with v h₁ h₂ h₃ h₄
  obtain ⟨u,_,hu⟩ := h₄ v.tone h₁.1
  obtain ⟨v',hv',hv⟩ := h₃
  refine ⟨fun w => (u.point w,v'.point w),⟨v',hv',fun _ => rfl⟩,?_⟩
  intro w hw
  obtain ⟨h₀,hz⟩ := hu _ h₁.2 w hw
  obtain ⟨h₀',hz'⟩ := hv _ h₂.2 w hw
  exact ⟨⟨h₀,restore hz hB hL (le_max_left ..) (le_max_left ..) (min_le_left ..)⟩,
    ⟨h₀',raise_price hz' hB' hL' (le_max_right ..) (le_max_right ..) (min_le_right ..)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (F.size_nonneg v.tone))⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
