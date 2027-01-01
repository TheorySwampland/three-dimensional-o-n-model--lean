module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Step

/-! Derive all ordinary-word fields for the measured experiment
from restoration, actual moment bounds and adjacent ring changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Filter Finset WordJet PowerSeries Real Reference
open Meet.Mixing (mean)
open Survey (allowance)
open Profile (base)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [Fintype A] [MeasurableSpace A]
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {a j k s : ℕ} {B L ε c C : ℝ}
    {R : ℕ → F.Tone → ℝ}
    {K : Channel a A} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {q : ℕ → ℤ → Letters A}
    {U : ℤ → Expansion ℕ A X}
    {r : Realization b t}

local notation "T" => fun j => Survey.panel K (Y j) m
local notation "G" => Profile.sample T U
local notation "Q" => q s (-(j:ℤ))


def Changes (l : Filter ℕ) (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ)
    (N : ℕ → ℕ) (p : ℕ → ℕ → List Signal.Mark → X → Direction) (ε : ℝ) :=
  ∀ k, ∃ D ≥ (1:ℝ), ∃ σ > (0:ℝ), ∃ H ≥ (1:ℝ), ∀ᶠ s in l,
    ∀ t, F.size t ≤ P s → ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s),
    ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
      Aligned k j w.card H σ (probe b p s j t x w) (probe b p s (j+1) t x w)

theorem moving (hC : 1 ≤ C) (hB : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < c)
    (hu : ∀ s n S, base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hv : Endpoints K Y m q l F b P N R ε C B L c)
    (h : Expenses K Y m q U l F b P N ε C)
    (hr : Changes l F b P N G ε) :
    Ordinary l F b P N G R ε C (allowance B L) c := by
  refine ⟨hC,by linarith [Survey.enough hB hL],hc,?_,h.control hv hB hL hu,?_⟩
  · filter_upwards [hv] with s hs t ht
    obtain ⟨v,he,h₁⟩ := hs t ht
    exact ⟨v,he,fun j hj x _ => (h₁ j hj).initial hB hL hc hu x⟩
  intro k
  obtain ⟨D,hD,σ,hσ,H,hH,h₂⟩ := hr k
  refine ⟨D,hD,σ/2,half_pos hσ,budget k H,by linarith [budget_lower k hH],?_⟩
  filter_upwards [h₂] with s hs t ht j hj x hx w hw
  exact (hs t ht j hj x hx w hw).bound hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
