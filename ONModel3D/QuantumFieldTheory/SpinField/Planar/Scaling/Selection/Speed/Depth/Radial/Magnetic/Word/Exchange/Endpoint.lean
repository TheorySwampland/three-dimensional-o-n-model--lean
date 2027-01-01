module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Panel

/-! The displaced endpoint is needed only on the labels retained for the comparison. Both stationary and next-visit readings are expressed in the same final units. -/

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

def Endpoint (K : Channel r A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (p : ℕ → ℤ → Letters A)
    (l : Filter ℕ) (F : Network.Flow.Frame κ) (b : Book κ) (a : ℕ → ℝ) (N : ℕ → ℕ)
    (Z : ℕ → Network.Table.Map F.Tone) (β ε C B L c : ℝ) : Prop :=
  ∀ M, ∀ᶠ v : Label F.size a M in comap Label.time l,
    ∃ r : Realization b v.tone, Z v.time v.tone =
      (Layer.load F β v.tone)⁻¹ * r.value ∧
      ∀ j ∈ Icc (Meet.Weight.start C (F.size v.tone)) (N v.time),
        Contact.Restoring K Y m p b v.tone v.time j r ε B L c

theorem following (h : Endpoints K Y m p l F b P N R ε C B L c)
    (hr : Room l a P N)
    (hz : ∀ M, ∀ᶠ v : Label F.size a M in comap Label.time l,
      Z v.time v.tone = (Layer.load F β v.tone)⁻¹ * R v.time v.tone) :
    Endpoint K Y m p l F b a N Z β ε C B L c := by
  intro M
  filter_upwards [hz M,tendsto_comap.eventually h,tendsto_comap.eventually (hr.graphs M)]
    with v hv hs ht
  obtain ⟨r,h₀,h₁⟩ := hs v.tone (v.active.trans ht)
  exact ⟨r,by rw [h₀]; exact hv,h₁⟩

theorem fixed {z : ℕ → ∀ t : F.Tone, Words t → ℝ}
    (hr : Room l a P N)
    (h : ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), ∀ w, Ready ε t j w →
        let V := Survey.panel K (Y j) m (marks b t j w)
        V.Positive (mean (p s (-(j:ℤ))) V.sites) ∧
          V.Restores (mean (p s (-(j:ℤ))) V.sites) (z s t w) j B L c)
    (hz : ∀ᶠ s in l, ∀ t : F.Tone, ∃ u : Realization b t, u.point = z s t ∧
      Z s t = (Layer.load F β t)⁻¹ * u.value) :
    Endpoint K Y m p l F b a N Z β ε C B L c := by
  intro M
  filter_upwards [tendsto_comap.eventually hz,tendsto_comap.eventually h,
    tendsto_comap.eventually (hr.graphs M)] with v hv hs ht
  obtain ⟨u,h₀,h₁⟩ := hv v.tone
  refine ⟨u,h₁,fun j hj w hw => ?_⟩
  rw [h₀]
  exact hs v.tone (v.active.trans ht) j hj w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
