module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Sharp

/-! An arbitrary moment order of a single coefficient costs at most the inverse square root of the displacement. -/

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
local notation "τ" => Request F ε a M D
local notation "Λ" => comap (Request.time (F := F) (ε := ε) (a := a) (B := M) (D := D)) l
local notation "W" => row K Y m p b y f

omit [DecidableEq κ] [Fintype κ] in
theorem inside_all (ha : PositiveScale l a) (hR : Room l a P N) (C : ℝ)
    (F : Network.Flow.Frame κ) (M : ℕ) :
    ∀ᶠ D in atTop, Inside l F a P N C M D := by
  filter_upwards [inside ha hR (le_max_left (1:ℝ) C) F M] with D hd
  filter_upwards [hd] with v hv
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hv.2
  exact ⟨hv.1,mem_Icc.mpr ⟨(Layer.later (F.size_nonneg v.tone)
    (le_max_right (1:ℝ) C)).trans h₁,h₂⟩⟩

omit [DecidableEq κ] [Fintype κ] in
set_option maxHeartbeats 800000 in
theorem coefficients (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hu : ∀ s i S, base ∘ Profile.test (S := S) U s i = mean (q s i) S)
    (he : Contact.Expenses K Y m q U l F b P N ε C)
    (hi : Inside l F a P N C M D) (hD : 1 ≤ D) (k d : ℕ) :
    ∀ᶠ v : τ in Λ, ∀ h : (W v).Valid U,
      ((W v).table U h).Individual (√(a v.time))⁻¹ k d (√(a v.time))⁻¹ := by
  obtain ⟨η,hη,hcut⟩ := small ha hD
  obtain ⟨A,_,hcost⟩ := he (k+d) η hη
  filter_upwards [labels.eventually hi,visit.eventually ha.pos,visit.eventually hy,
    visit.eventually hcost,visit.eventually (hcut (multiple k d * A))] with v hi ha hy hc hsmall h
  have hp := hc _ hi.1 _ hi.2 _ (direction ha hy) _ v.ready
  have ht := measured_individual (k := k) (d := d) (hu _ _ _) h hp
  intro i hᵢ t
  exact (ht i hᵢ t).trans ((mul_assoc _ _ _).ge.trans hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
