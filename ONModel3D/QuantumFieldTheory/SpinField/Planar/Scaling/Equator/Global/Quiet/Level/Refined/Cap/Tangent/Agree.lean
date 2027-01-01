module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Local

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Linear
import Mathlib.Tactic.Linarith

/-! No choice of the auxiliary circles, spacing or one-sided orientation changes the equality of the two vacuum responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent


open Filter MeasureTheory Set Real Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Corner.Mix (Admissible Together)
open Cap.Local (Ladder response)
open Cap.Window (head front rear)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y z w Ω : H} {P Q R B : VonNeumannAlgebra H} {t s b i o : ℝ}
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ}

local notation "Rate" => Corner.Approx.Rate

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s
local notation "I" => W (ball c i)
local notation "D" => W (ball c b)
local notation "O" => W (ball c o)
variable {κ δ : ℝ}

variable [TopologicalSpace.SeparableSpace H]

open Cap.Window (innerForm outerForm)

theorem agree (m : Refined.Surface.State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (p : Pair W κ c b δ i o) (hx : Both I O x G.vacuum)
    (d : ℕ → ℝ) :
    response (innerForm W G.vacuum κ d c b i o) G.vacuum x =
      response (outerForm W G.vacuum κ d c b i o) G.vacuum x := by
  have h := vanish m hr hΩ p hx
  unfold response delta front rear at h
  unfold response innerForm outerForm Window.form
  linarith only [h]

theorem spherical {X : ℕ → H}
    (m : Refined.Surface.State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (p : Pair W κ c b δ i o)
    (h : Passage.SphereLimit G X x) (d : ℕ → ℝ) :
    let F := response (innerForm W G.vacuum κ d c b i o) G.vacuum
    let J := response (outerForm W G.vacuum κ d c b i o) G.vacuum
    F x = J x ∧ ∀ n, F (X n) = J (X n) := by
  have hs := m.scale
  obtain ⟨C,hC⟩ := h.prepare (s*6) (by positivity)
  have h₁ : Passage.Stream (W (ball 0 6)) G.vacuum X x C := by
    rw [Scalar.position hs,smul_zero]
    exact hC
  obtain ⟨C₁,hD⟩ := h.outside m.net m.circles (s • c) (mul_pos hs p.cuts.pos)
  have h₂ : Passage.Stream (I).commutant G.vacuum X x C₁ := by
    rw [Scalar.position hs]
    exact hD
  have hl : O ≤ W (ball 0 6) :=
    ((m.net.placed hs).planar.isotone p.room).trans
      (Quest.room (m.net.placed hs) p.target.ratio).inside
  have hh := h₁.mono hl
  exact ⟨agree m hr hΩ p ⟨rate hh.original,rate h₂.original⟩ d,
    fun n => agree m hr hΩ p ⟨rate (hh.prepares n),rate (h₂.prepares n)⟩ d⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end
